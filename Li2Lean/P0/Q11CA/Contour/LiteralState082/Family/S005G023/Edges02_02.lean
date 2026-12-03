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

def q11EdgeS005G023082P02U : Rat := ((-8160153411179210829659 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082P02LogArgument : Rat := ((780056434235081675517814674155165067114056281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082P02AtanArgument : Rat := ((-8160153411179210829659 : Rat) / 26710827964350000000000)
theorem q11EdgeS005G023082P02U_exact : q11EdgeS005G023082X - pinnedEdge 2 = q11EdgeS005G023082P02U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 32 - (16 : Int) * 32210325147922502045000) * (32210325147922502045000 : Int) = (-8160153411179210829659 : Int) * 32210325147922502045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X - pinnedEdge 2) = N3.frac (-8160153411179210829659) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082P02U = N3.frac (-8160153411179210829659) (32210325147922502045000) := by simp only [q11EdgeS005G023082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-8160153411179210829659 : Int) * 32210325147922502045000 = (-8160153411179210829659 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X - pinnedEdge 2) = q11EdgeS005G023082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082P02LogArgument_exact : q11EdgeS005G023082P02U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082P02LogArgument := by
  have hBridge1 : q11EdgeS005G023082P02U = N3.frac (-8160153411179210829659) (32210325147922502045000) := by simp only [q11EdgeS005G023082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-8160153411179210829659 : Int) * (-8160153411179210829659 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (66588103693979710646892174155165067114056281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P02U * q11EdgeS005G023082P02U) = N3.frac (66588103693979710646892174155165067114056281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02U ^ 2) = (q11EdgeS005G023082P02U * q11EdgeS005G023082P02U) := pow_two q11EdgeS005G023082P02U
  have hBridge8 : (q11EdgeS005G023082P02U ^ 2) = N3.frac (66588103693979710646892174155165067114056281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((66588103693979710646892174155165067114056281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (780056434235081675517814674155165067114056281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082P02U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (780056434235081675517814674155165067114056281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082P02LogArgument = N3.frac (780056434235081675517814674155165067114056281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (780056434235081675517814674155165067114056281 : Int) * 1037505046134888753246295861253029182025000000 = (780056434235081675517814674155165067114056281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082P02U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082P02AtanArgument_exact : q11EdgeS005G023082P02U / q11EdgeS005G023082Y = q11EdgeS005G023082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G023082P02U = N3.frac (-8160153411179210829659) (32210325147922502045000) := by simp only [q11EdgeS005G023082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-8160153411179210829659 : Int) * 6442065029584500409 * (26710827964350000000000 : Int) = (-8160153411179210829659 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P02U / q11EdgeS005G023082Y) = N3.frac (-8160153411179210829659) (26710827964350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082P02AtanArgument = N3.frac (-8160153411179210829659) (26710827964350000000000) := by simp only [q11EdgeS005G023082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-8160153411179210829659 : Int) * 26710827964350000000000 = (-8160153411179210829659 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P02U / q11EdgeS005G023082Y) = q11EdgeS005G023082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082P02LogK : Int := 0
def q11EdgeS005G023082P02LogDown : Rat := ((413338288309 : Rat) / 549755813888)
def q11EdgeS005G023082P02LogUp : Rat := ((826676576619 : Rat) / 1099511627776)
def q11EdgeS005G023082P02LogY : Rat := ((-136417525579 : Rat) / 963094102197)
theorem q11EdgeS005G023082P02LogK_exact : logRed q11EdgeS005G023082P02LogArgument = q11EdgeS005G023082P02LogK := by
  have hBridge1 : q11EdgeS005G023082P02LogArgument = N3.frac (780056434235081675517814674155165067114056281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (152537374056527770280219161106610410551990121 : Int) * 780056434235081675517814674155165067114056281 + (-114686439875539648691007242791926403108551574 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082P02LogArgument.num = (780056434235081675517814674155165067114056281 : Int) ∧ q11EdgeS005G023082P02LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (152537374056527770280219161106610410551990121) (-114686439875539648691007242791926403108551574) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 780056434235081675517814674155165067114056281 := by decide +kernel
  have hInt6 : (780056434235081675517814674155165067114056281 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 780056434235081675517814674155165067114056281 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (780056434235081675517814674155165067114056281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (780056434235081675517814674155165067114056281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P02LogArgument / pow2z (0 : Int)) = N3.frac (780056434235081675517814674155165067114056281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (780056434235081675517814674155165067114056281 : Int) * 3 ≤ (4 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082P02LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1037505046134888753246295861253029182025000000 ≤ (780056434235081675517814674155165067114056281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082P02LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 149 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 780056434235081675517814674155165067114056281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082P02LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G023082P02LogDown_exact : rdn (q11EdgeS005G023082P02LogArgument / pow2z q11EdgeS005G023082P02LogK) = q11EdgeS005G023082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P02LogArgument = N3.frac (780056434235081675517814674155165067114056281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (780056434235081675517814674155165067114056281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (780056434235081675517814674155165067114056281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P02LogArgument / pow2z q11EdgeS005G023082P02LogK) = N3.frac (780056434235081675517814674155165067114056281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : (826676576618 : Int) * 1037505046134888753246295861253029182025000000 ≤ (780056434235081675517814674155165067114056281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (780056434235081675517814674155165067114056281 : Int) * 1099511627776 < ((826676576618 : Int)+1) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082P02LogArgument / pow2z q11EdgeS005G023082P02LogK)) = N3.frac (826676576618) 1099511627776 := root129_rdn_cert (826676576618 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P02LogDown = N3.frac (413338288309) (549755813888) := by simp only [q11EdgeS005G023082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (826676576618 : Int) * 549755813888 = (413338288309 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082P02LogArgument / pow2z q11EdgeS005G023082P02LogK)) = q11EdgeS005G023082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P02LogUp_exact : rup (q11EdgeS005G023082P02LogArgument / pow2z q11EdgeS005G023082P02LogK) = q11EdgeS005G023082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P02LogArgument = N3.frac (780056434235081675517814674155165067114056281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (780056434235081675517814674155165067114056281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (780056434235081675517814674155165067114056281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P02LogArgument / pow2z q11EdgeS005G023082P02LogK) = N3.frac (780056434235081675517814674155165067114056281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : ((826676576619 : Int)-1) * 1037505046134888753246295861253029182025000000 < (780056434235081675517814674155165067114056281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (780056434235081675517814674155165067114056281 : Int) * 1099511627776 ≤ (826676576619 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082P02LogArgument / pow2z q11EdgeS005G023082P02LogK)) = N3.frac (826676576619) 1099511627776 := root129_rup_cert (826676576619 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P02LogUp = N3.frac (826676576619) (1099511627776) := by simp only [q11EdgeS005G023082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (826676576619 : Int) * 1099511627776 = (826676576619 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082P02LogArgument / pow2z q11EdgeS005G023082P02LogK)) = q11EdgeS005G023082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P02LogY_exact : logCoordinate q11EdgeS005G023082P02LogDown = q11EdgeS005G023082P02LogY := by
  have hBridge1 : q11EdgeS005G023082P02LogDown = N3.frac (413338288309) (549755813888) := by simp only [q11EdgeS005G023082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((413338288309 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136417525579 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082P02LogDown - (1 : Rat)) = N3.frac (-136417525579) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((413338288309 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963094102197 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P02LogDown + (1 : Rat)) = N3.frac (963094102197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-136417525579 : Int) * 549755813888 * (963094102197 : Int) = (-136417525579 : Int) * 549755813888 * (963094102197 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082P02LogDown - (1 : Rat)) / (q11EdgeS005G023082P02LogDown + (1 : Rat))) = N3.frac (-136417525579) (963094102197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082P02LogDown = ((q11EdgeS005G023082P02LogDown - (1 : Rat)) / (q11EdgeS005G023082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082P02LogDown = N3.frac (-136417525579) (963094102197) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-136417525579 : Int) * 963094102197 = (-136417525579 : Int) * 963094102197 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082P02LogDown = q11EdgeS005G023082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082P02LogH0 : Rat := ((9856307154429991946961858153598094077572630243969677153802344092987742812484992329897188508520821734363798566777324161604 : Rat) / 9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995)
def q11EdgeS005G023082P02LogH1 : Rat := ((3561209422573319298147856930542092783752590365945621919203506517563185324087964232941471431580849 : Rat) / 10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555)
def q11EdgeS005G023082P02LogH2 : Rat := ((2308959349981360074423171337737058654589487299629586134952675268074012704 : Rat) / 11379136454184325170911892486104504440799718636719853791425170940868272395)
def q11EdgeS005G023082P02LogH3 : Rat := ((356072216554966823602060148572068291129083523845 : Rat) / 2453589216978496103029841108008985574209345882631)
def q11EdgeS005G023082P02LogH4 : Rat := ((128031363186654004395828 : Rat) / 1133672527394788920277211)
def q11EdgeS005G023082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P02LogP1 : Rat := ((18609741285097119285241 : Rat) / 927550249686645480226809)
def q11EdgeS005G023082P02LogP2 : Rat := ((346322470698248180769247689904935722720428081 : Rat) / 860349465693758373789684544366787149398082322481)
def q11EdgeS005G023082P02LogP3 : Rat := ((6444971580910026537654722822721897941578520740487679824296265252521 : Rat) / 798017361722017609388626226298237973770369878419314421736310689359593129)
def q11EdgeS005G023082P02LogP4 : Rat := ((119939253710538969761575241966906808849941036175687401369662011055453113776635583893342561 : Rat) / 740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361)
def q11EdgeS005G023082P02LogP5 : Rat := ((2232038481480754919766059888917530944088418686985530833181742358157662494766313740405392792122779006502684442201 : Rat) / 686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049)
def q11EdgeS005G023082P02LogP6 : Rat := ((41537658678737886745289125189675863609809742392044492501088701134267486291624051249164028174001232235797107719581286772459331896855441 : Rat) / 636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641)
theorem q11EdgeS005G023082P02LogH6_exact : hsum (q11EdgeS005G023082P02LogY ^ 2) 6 0 = q11EdgeS005G023082P02LogH6 := by
  have hBridge1 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge8 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082P02LogH5_exact : hsum (q11EdgeS005G023082P02LogY ^ 2) 5 1 = q11EdgeS005G023082P02LogH5 := by
  have hBridge1 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge8 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18609741285097119285241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927550249686645480226809 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH6)) = q11EdgeS005G023082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 5 0 q11EdgeS005G023082P02LogH6 q11EdgeS005G023082P02LogH5 q11EdgeS005G023082P02LogH6_exact hBridge32
theorem q11EdgeS005G023082P02LogH4_exact : hsum (q11EdgeS005G023082P02LogY ^ 2) 4 2 = q11EdgeS005G023082P02LogH4 := by
  have hBridge1 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge8 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P02LogH4 = N3.frac (128031363186654004395828) (1133672527394788920277211) := by simp only [q11EdgeS005G023082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10203052746553100282494899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18609741285097119285241 : Int) * (1 : Int) * (10203052746553100282494899 : Int) = (18609741285097119285241 : Int) * 927550249686645480226809 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH5) = N3.frac (18609741285097119285241) (10203052746553100282494899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10203052746553100282494899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1133672527394788920277211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10203052746553100282494899 + (18609741285097119285241 : Int) * 9) * (1133672527394788920277211 : Int) = (128031363186654004395828 : Int) * 9 * 10203052746553100282494899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH5)) = N3.frac (128031363186654004395828) (1133672527394788920277211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1133672527394788920277211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1133672527394788920277211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128031363186654004395828 : Int) * 1133672527394788920277211 = (128031363186654004395828 : Int) * 1133672527394788920277211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH5)) = q11EdgeS005G023082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 4 1 q11EdgeS005G023082P02LogH5 q11EdgeS005G023082P02LogH4 q11EdgeS005G023082P02LogH5_exact hBridge32
theorem q11EdgeS005G023082P02LogH3_exact : hsum (q11EdgeS005G023082P02LogY ^ 2) 3 3 = q11EdgeS005G023082P02LogH3 := by
  have hBridge1 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge8 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P02LogH3 = N3.frac (356072216554966823602060148572068291129083523845) (2453589216978496103029841108008985574209345882631) := by simp only [q11EdgeS005G023082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P02LogH4 = N3.frac (128031363186654004395828) (1133672527394788920277211) := by simp only [q11EdgeS005G023082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1133672527394788920277211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (350512745282642300432834444001283653458477983233 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18609741285097119285241 : Int) * (128031363186654004395828 : Int) * (350512745282642300432834444001283653458477983233 : Int) = (794210181760646167032243510112091095800791516 : Int) * 927550249686645480226809 * 1133672527394788920277211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH4) = N3.frac (794210181760646167032243510112091095800791516) (350512745282642300432834444001283653458477983233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (350512745282642300432834444001283653458477983233 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2453589216978496103029841108008985574209345882631 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 350512745282642300432834444001283653458477983233 + (794210181760646167032243510112091095800791516 : Int) * 7) * (2453589216978496103029841108008985574209345882631 : Int) = (356072216554966823602060148572068291129083523845 : Int) * 7 * 350512745282642300432834444001283653458477983233 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH4)) = N3.frac (356072216554966823602060148572068291129083523845) (2453589216978496103029841108008985574209345882631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2453589216978496103029841108008985574209345882631 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2453589216978496103029841108008985574209345882631 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (356072216554966823602060148572068291129083523845 : Int) * 2453589216978496103029841108008985574209345882631 = (356072216554966823602060148572068291129083523845 : Int) * 2453589216978496103029841108008985574209345882631 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH4)) = q11EdgeS005G023082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 3 2 q11EdgeS005G023082P02LogH4 q11EdgeS005G023082P02LogH3 q11EdgeS005G023082P02LogH4_exact hBridge32
theorem q11EdgeS005G023082P02LogH2_exact : hsum (q11EdgeS005G023082P02LogY ^ 2) 2 4 = q11EdgeS005G023082P02LogH2 := by
  have hBridge1 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge8 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P02LogH2 = N3.frac (2308959349981360074423171337737058654589487299629586134952675268074012704) (11379136454184325170911892486104504440799718636719853791425170940868272395) := by simp only [q11EdgeS005G023082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P02LogH3 = N3.frac (356072216554966823602060148572068291129083523845) (2453589216978496103029841108008985574209345882631) := by simp only [q11EdgeS005G023082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2453589216978496103029841108008985574209345882631 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2275827290836865034182378497220900888159943727343970758285034188173654479 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18609741285097119285241 : Int) * (356072216554966823602060148572068291129083523845 : Int) * (2275827290836865034182378497220900888159943727343970758285034188173654479 : Int) = (6626411828899008048158568103231553285908714457123075333528215980071645 : Int) * 927550249686645480226809 * 2453589216978496103029841108008985574209345882631 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH3) = N3.frac (6626411828899008048158568103231553285908714457123075333528215980071645) (2275827290836865034182378497220900888159943727343970758285034188173654479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2275827290836865034182378497220900888159943727343970758285034188173654479 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11379136454184325170911892486104504440799718636719853791425170940868272395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2275827290836865034182378497220900888159943727343970758285034188173654479 + (6626411828899008048158568103231553285908714457123075333528215980071645 : Int) * 5) * (11379136454184325170911892486104504440799718636719853791425170940868272395 : Int) = (2308959349981360074423171337737058654589487299629586134952675268074012704 : Int) * 5 * 2275827290836865034182378497220900888159943727343970758285034188173654479 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH3)) = N3.frac (2308959349981360074423171337737058654589487299629586134952675268074012704) (11379136454184325170911892486104504440799718636719853791425170940868272395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11379136454184325170911892486104504440799718636719853791425170940868272395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11379136454184325170911892486104504440799718636719853791425170940868272395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2308959349981360074423171337737058654589487299629586134952675268074012704 : Int) * 11379136454184325170911892486104504440799718636719853791425170940868272395 = (2308959349981360074423171337737058654589487299629586134952675268074012704 : Int) * 11379136454184325170911892486104504440799718636719853791425170940868272395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH3)) = q11EdgeS005G023082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 2 3 q11EdgeS005G023082P02LogH3 q11EdgeS005G023082P02LogH2 q11EdgeS005G023082P02LogH3_exact hBridge32
theorem q11EdgeS005G023082P02LogH1_exact : hsum (q11EdgeS005G023082P02LogY ^ 2) 1 5 = q11EdgeS005G023082P02LogH1 := by
  have hBridge1 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge8 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P02LogH1 = N3.frac (3561209422573319298147856930542092783752590365945621919203506517563185324087964232941471431580849) (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555) := by simp only [q11EdgeS005G023082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P02LogH2 = N3.frac (2308959349981360074423171337737058654589487299629586134952675268074012704) (11379136454184325170911892486104504440799718636719853791425170940868272395) := by simp only [q11EdgeS005G023082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11379136454184325170911892486104504440799718636719853791425170940868272395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18609741285097119285241 : Int) * (2308959349981360074423171337737058654589487299629586134952675268074012704 : Int) * (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 : Int) = (42969136140959125039164277861615051884470037473831298413905055066958644242639410820499233701664 : Int) * 927550249686645480226809 * 11379136454184325170911892486104504440799718636719853791425170940868272395 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH2) = N3.frac (42969136140959125039164277861615051884470037473831298413905055066958644242639410820499233701664) (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 + (42969136140959125039164277861615051884470037473831298413905055066958644242639410820499233701664 : Int) * 3) * (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 : Int) = (3561209422573319298147856930542092783752590365945621919203506517563185324087964232941471431580849 : Int) * 3 * 10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH2)) = N3.frac (3561209422573319298147856930542092783752590365945621919203506517563185324087964232941471431580849) (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3561209422573319298147856930542092783752590365945621919203506517563185324087964232941471431580849 : Int) * 10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 = (3561209422573319298147856930542092783752590365945621919203506517563185324087964232941471431580849 : Int) * 10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH2)) = q11EdgeS005G023082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 1 4 q11EdgeS005G023082P02LogH2 q11EdgeS005G023082P02LogH1 q11EdgeS005G023082P02LogH2_exact hBridge32
theorem q11EdgeS005G023082P02LogH0_exact : hsum (q11EdgeS005G023082P02LogY ^ 2) 0 6 = q11EdgeS005G023082P02LogH0 := by
  have hBridge1 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge8 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P02LogH0 = N3.frac (9856307154429991946961858153598094077572630243969677153802344092987742812484992329897188508520821734363798566777324161604) (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995) := by simp only [q11EdgeS005G023082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P02LogH1 = N3.frac (3561209422573319298147856930542092783752590365945621919203506517563185324087964232941471431580849) (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555) := by simp only [q11EdgeS005G023082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18609741285097119285241 : Int) * (3561209422573319298147856930542092783752590365945621919203506517563185324087964232941471431580849 : Int) * (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 : Int) = (66273186016139573195943232255735553148331334392653853848925330984528454726792514529104901915452226983072918089583949609 : Int) * 927550249686645480226809 * 10554720859297080519326077958041433195604360985415371862368804387488680039535974466362916593637555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH1) = N3.frac (66273186016139573195943232255735553148331334392653853848925330984528454726792514529104901915452226983072918089583949609) (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 + (66273186016139573195943232255735553148331334392653853848925330984528454726792514529104901915452226983072918089583949609 : Int) * 1) * (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 : Int) = (9856307154429991946961858153598094077572630243969677153802344092987742812484992329897188508520821734363798566777324161604 : Int) * 1 * 9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH1)) = N3.frac (9856307154429991946961858153598094077572630243969677153802344092987742812484992329897188508520821734363798566777324161604) (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9856307154429991946961858153598094077572630243969677153802344092987742812484992329897188508520821734363798566777324161604 : Int) * 9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 = (9856307154429991946961858153598094077572630243969677153802344092987742812484992329897188508520821734363798566777324161604 : Int) * 9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P02LogY ^ 2) * q11EdgeS005G023082P02LogH1)) = q11EdgeS005G023082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 0 5 q11EdgeS005G023082P02LogH1 q11EdgeS005G023082P02LogH0 q11EdgeS005G023082P02LogH1_exact hBridge32
theorem q11EdgeS005G023082P02LogP0_exact : (q11EdgeS005G023082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P02LogP0 := by
  have hBridge1 : q11EdgeS005G023082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082P02LogP1_exact : (q11EdgeS005G023082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P02LogP1 := by
  have hBridge1 : q11EdgeS005G023082P02LogP1 = N3.frac (18609741285097119285241) (927550249686645480226809) := by simp only [q11EdgeS005G023082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge10 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (18609741285097119285241 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 1 * 927550249686645480226809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P02LogP0 * (q11EdgeS005G023082P02LogY ^ 2)) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18609741285097119285241 : Int) * 927550249686645480226809 = (18609741285097119285241 : Int) * 927550249686645480226809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P02LogP0 * (q11EdgeS005G023082P02LogY ^ 2)) = q11EdgeS005G023082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 0 q11EdgeS005G023082P02LogP0 q11EdgeS005G023082P02LogP1 q11EdgeS005G023082P02LogP0_exact hBridge19
theorem q11EdgeS005G023082P02LogP2_exact : (q11EdgeS005G023082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P02LogP2 := by
  have hBridge1 : q11EdgeS005G023082P02LogP2 = N3.frac (346322470698248180769247689904935722720428081) (860349465693758373789684544366787149398082322481) := by simp only [q11EdgeS005G023082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P02LogP1 = N3.frac (18609741285097119285241) (927550249686645480226809) := by simp only [q11EdgeS005G023082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge10 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge9.trans hBridge8
  have hInt11 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (860349465693758373789684544366787149398082322481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18609741285097119285241 : Int) * (18609741285097119285241 : Int) * (860349465693758373789684544366787149398082322481 : Int) = (346322470698248180769247689904935722720428081 : Int) * 927550249686645480226809 * 927550249686645480226809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P02LogP1 * (q11EdgeS005G023082P02LogY ^ 2)) = N3.frac (346322470698248180769247689904935722720428081) (860349465693758373789684544366787149398082322481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (860349465693758373789684544366787149398082322481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (860349465693758373789684544366787149398082322481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (346322470698248180769247689904935722720428081 : Int) * 860349465693758373789684544366787149398082322481 = (346322470698248180769247689904935722720428081 : Int) * 860349465693758373789684544366787149398082322481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P02LogP1 * (q11EdgeS005G023082P02LogY ^ 2)) = q11EdgeS005G023082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 1 q11EdgeS005G023082P02LogP1 q11EdgeS005G023082P02LogP2 q11EdgeS005G023082P02LogP1_exact hBridge19
theorem q11EdgeS005G023082P02LogP3_exact : (q11EdgeS005G023082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P02LogP3 := by
  have hBridge1 : q11EdgeS005G023082P02LogP3 = N3.frac (6444971580910026537654722822721897941578520740487679824296265252521) (798017361722017609388626226298237973770369878419314421736310689359593129) := by simp only [q11EdgeS005G023082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P02LogP2 = N3.frac (346322470698248180769247689904935722720428081) (860349465693758373789684544366787149398082322481) := by simp only [q11EdgeS005G023082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge10 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge9.trans hBridge8
  have hInt11 : (860349465693758373789684544366787149398082322481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (798017361722017609388626226298237973770369878419314421736310689359593129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (346322470698248180769247689904935722720428081 : Int) * (18609741285097119285241 : Int) * (798017361722017609388626226298237973770369878419314421736310689359593129 : Int) = (6444971580910026537654722822721897941578520740487679824296265252521 : Int) * 860349465693758373789684544366787149398082322481 * 927550249686645480226809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P02LogP2 * (q11EdgeS005G023082P02LogY ^ 2)) = N3.frac (6444971580910026537654722822721897941578520740487679824296265252521) (798017361722017609388626226298237973770369878419314421736310689359593129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798017361722017609388626226298237973770369878419314421736310689359593129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (798017361722017609388626226298237973770369878419314421736310689359593129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6444971580910026537654722822721897941578520740487679824296265252521 : Int) * 798017361722017609388626226298237973770369878419314421736310689359593129 = (6444971580910026537654722822721897941578520740487679824296265252521 : Int) * 798017361722017609388626226298237973770369878419314421736310689359593129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P02LogP2 * (q11EdgeS005G023082P02LogY ^ 2)) = q11EdgeS005G023082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 2 q11EdgeS005G023082P02LogP2 q11EdgeS005G023082P02LogP3 q11EdgeS005G023082P02LogP2_exact hBridge19
theorem q11EdgeS005G023082P02LogP4_exact : (q11EdgeS005G023082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P02LogP4 := by
  have hBridge1 : q11EdgeS005G023082P02LogP4 = N3.frac (119939253710538969761575241966906808849941036175687401369662011055453113776635583893342561) (740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361) := by simp only [q11EdgeS005G023082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P02LogP3 = N3.frac (6444971580910026537654722822721897941578520740487679824296265252521) (798017361722017609388626226298237973770369878419314421736310689359593129) := by simp only [q11EdgeS005G023082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge10 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge9.trans hBridge8
  have hInt11 : (798017361722017609388626226298237973770369878419314421736310689359593129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6444971580910026537654722822721897941578520740487679824296265252521 : Int) * (18609741285097119285241 : Int) * (740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361 : Int) = (119939253710538969761575241966906808849941036175687401369662011055453113776635583893342561 : Int) * 798017361722017609388626226298237973770369878419314421736310689359593129 * 927550249686645480226809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P02LogP3 * (q11EdgeS005G023082P02LogY ^ 2)) = N3.frac (119939253710538969761575241966906808849941036175687401369662011055453113776635583893342561) (740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (119939253710538969761575241966906808849941036175687401369662011055453113776635583893342561 : Int) * 740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361 = (119939253710538969761575241966906808849941036175687401369662011055453113776635583893342561 : Int) * 740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P02LogP3 * (q11EdgeS005G023082P02LogY ^ 2)) = q11EdgeS005G023082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 3 q11EdgeS005G023082P02LogP3 q11EdgeS005G023082P02LogP4 q11EdgeS005G023082P02LogP3_exact hBridge19
theorem q11EdgeS005G023082P02LogP5_exact : (q11EdgeS005G023082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P02LogP5 := by
  have hBridge1 : q11EdgeS005G023082P02LogP5 = N3.frac (2232038481480754919766059888917530944088418686985530833181742358157662494766313740405392792122779006502684442201) (686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049) := by simp only [q11EdgeS005G023082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P02LogP4 = N3.frac (119939253710538969761575241966906808849941036175687401369662011055453113776635583893342561) (740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361) := by simp only [q11EdgeS005G023082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge10 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge9.trans hBridge8
  have hInt11 : (740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (119939253710538969761575241966906808849941036175687401369662011055453113776635583893342561 : Int) * (18609741285097119285241 : Int) * (686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049 : Int) = (2232038481480754919766059888917530944088418686985530833181742358157662494766313740405392792122779006502684442201 : Int) * 740201203119535516939750921732775834496929211964194909828461606395310028746678728809866877995361 * 927550249686645480226809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P02LogP4 * (q11EdgeS005G023082P02LogY ^ 2)) = N3.frac (2232038481480754919766059888917530944088418686985530833181742358157662494766313740405392792122779006502684442201) (686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2232038481480754919766059888917530944088418686985530833181742358157662494766313740405392792122779006502684442201 : Int) * 686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049 = (2232038481480754919766059888917530944088418686985530833181742358157662494766313740405392792122779006502684442201 : Int) * 686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P02LogP4 * (q11EdgeS005G023082P02LogY ^ 2)) = q11EdgeS005G023082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 4 q11EdgeS005G023082P02LogP4 q11EdgeS005G023082P02LogP5 q11EdgeS005G023082P02LogP4_exact hBridge19
theorem q11EdgeS005G023082P02LogP6_exact : (q11EdgeS005G023082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P02LogP6 := by
  have hBridge1 : q11EdgeS005G023082P02LogP6 = N3.frac (41537658678737886745289125189675863609809742392044492501088701134267486291624051249164028174001232235797107719581286772459331896855441) (636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641) := by simp only [q11EdgeS005G023082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P02LogP5 = N3.frac (2232038481480754919766059888917530944088418686985530833181742358157662494766313740405392792122779006502684442201) (686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049) := by simp only [q11EdgeS005G023082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge10 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge9.trans hBridge8
  have hInt11 : (686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2232038481480754919766059888917530944088418686985530833181742358157662494766313740405392792122779006502684442201 : Int) * (18609741285097119285241 : Int) * (636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641 : Int) = (41537658678737886745289125189675863609809742392044492501088701134267486291624051249164028174001232235797107719581286772459331896855441 : Int) * 686573810771880556082284942535697870544041741710596439217512484608017630284341285753086382800896043374752188349529833049 * 927550249686645480226809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P02LogP5 * (q11EdgeS005G023082P02LogY ^ 2)) = N3.frac (41537658678737886745289125189675863609809742392044492501088701134267486291624051249164028174001232235797107719581286772459331896855441) (636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41537658678737886745289125189675863609809742392044492501088701134267486291624051249164028174001232235797107719581286772459331896855441 : Int) * 636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641 = (41537658678737886745289125189675863609809742392044492501088701134267486291624051249164028174001232235797107719581286772459331896855441 : Int) * 636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P02LogP5 * (q11EdgeS005G023082P02LogY ^ 2)) = q11EdgeS005G023082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02LogY ^ 2) 5 q11EdgeS005G023082P02LogP5 q11EdgeS005G023082P02LogP6 q11EdgeS005G023082P02LogP5_exact hBridge19
def q11EdgeS005G023082P02LogPositive : QI := ⟨((-19599334021 : Rat) / 68719476736), ((-78397336073 : Rat) / 274877906944)⟩
theorem q11EdgeS005G023082P02LogPositive_exact : logPos q11EdgeS005G023082P02LogArgument q11EdgeS005G023082P02LogK = q11EdgeS005G023082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082P02LogArgument q11EdgeS005G023082P02LogK q11EdgeS005G023082P02LogDown q11EdgeS005G023082P02LogUp q11EdgeS005G023082P02LogY q11EdgeS005G023082P02LogH0 q11EdgeS005G023082P02LogP6 q11EdgeS005G023082P02LogPositive
    q11EdgeS005G023082P02LogDown_exact q11EdgeS005G023082P02LogUp_exact q11EdgeS005G023082P02LogY_exact q11EdgeS005G023082P02LogH0_exact q11EdgeS005G023082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P02LogDown = N3.frac (413338288309) (549755813888) := by simp only [q11EdgeS005G023082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P02LogUp = N3.frac (826676576619) (1099511627776) := by simp only [q11EdgeS005G023082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P02LogY = N3.frac (-136417525579) (963094102197) := by simp only [q11EdgeS005G023082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082P02LogH0 = N3.frac (9856307154429991946961858153598094077572630243969677153802344092987742812484992329897188508520821734363798566777324161604) (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995) := by simp only [q11EdgeS005G023082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P02LogP6 = N3.frac (41537658678737886745289125189675863609809742392044492501088701134267486291624051249164028174001232235797107719581286772459331896855441) (636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641) := by simp only [q11EdgeS005G023082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (413338288309 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963094102197 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-136417525579 : Int) * 1 < (0 : Int) * 963094102197 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082P02LogY) = N3.frac (136417525579) (963094102197) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136417525579) (963094102197))
  have hInt18 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-136417525579 : Int) * (9856307154429991946961858153598094077572630243969677153802344092987742812484992329897188508520821734363798566777324161604 : Int) * (9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015 : Int) = (-1344573033353934129589433296005837709712912696537042443629203192415314959655644841717368519801324058401672634274949158412788399668716 : Int) * 963094102197 * 9790033968413852373765914921342358524424298909577023299953418762003214357758199815368083606605369507380725648687740211995 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogH0) = N3.frac (-1344573033353934129589433296005837709712912696537042443629203192415314959655644841717368519801324058401672634274949158412788399668716) (9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1344573033353934129589433296005837709712912696537042443629203192415314959655644841717368519801324058401672634274949158412788399668716 : Int) * (9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015 : Int) = (-2689146066707868259178866592011675419425825393074084887258406384830629919311289683434737039602648116803345268549898316825576799337432 : Int) * 1 * 9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogH0)) = N3.frac (-2689146066707868259178866592011675419425825393074084887258406384830629919311289683434737039602648116803345268549898316825576799337432) (9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (613328863617201569971190720338728983442723105549023401916301783109348351184100992056628138705949198833136877723152388242146894941876940598112046675869478277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (136417525579 : Int) * (41537658678737886745289125189675863609809742392044492501088701134267486291624051249164028174001232235797107719581286772459331896855441 : Int) * (613328863617201569971190720338728983442723105549023401916301783109348351184100992056628138705949198833136877723152388242146894941876940598112046675869478277 : Int) = (5666464615298497008511884293313140350710135808090130201873341572331821124615655864734440715793489761304371301790198547451705261776527712282825339 : Int) * 963094102197 * 636831709609769496000990077319084172120559329976327914331849146747213772548780367117769356232386765935522970146747262629625868276618980424010641 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) = N3.frac (5666464615298497008511884293313140350710135808090130201873341572331821124615655864734440715793489761304371301790198547451705261776527712282825339) (613328863617201569971190720338728983442723105549023401916301783109348351184100992056628138705949198833136877723152388242146894941876940598112046675869478277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (963094102197 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-136417525579 : Int) * (-136417525579 : Int) * (927550249686645480226809 : Int) = (18609741285097119285241 : Int) * 963094102197 * 963094102197 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) = N3.frac (18609741285097119285241) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082P02LogY ^ 2) = (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogY) := pow_two q11EdgeS005G023082P02LogY
  have hBridge39 : (q11EdgeS005G023082P02LogY ^ 2) = N3.frac (18609741285097119285241) (927550249686645480226809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 927550249686645480226809 - (18609741285097119285241 : Int) * 1) * (927550249686645480226809 : Int) = (908940508401548360941568 : Int) * 1 * 927550249686645480226809 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2)) = N3.frac (908940508401548360941568) (927550249686645480226809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (613328863617201569971190720338728983442723105549023401916301783109348351184100992056628138705949198833136877723152388242146894941876940598112046675869478277 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (927550249686645480226809 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (601023447842202108535547458114264689981376463506403786622414616436399894859357849875000721230532149556462606417622122257627333154498580199289824541256187904 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (908940508401548360941568 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (5666464615298497008511884293313140350710135808090130201873341572331821124615655864734440715793489761304371301790198547451705261776527712282825339 : Int) * 927550249686645480226809 * (601023447842202108535547458114264689981376463506403786622414616436399894859357849875000721230532149556462606417622122257627333154498580199289824541256187904 : Int) = (5666464615298497008511884293313140350710135808090130201873341572331821124615655864734440715793489761304371301790198547451705261776527712282825339 : Int) * 613328863617201569971190720338728983442723105549023401916301783109348351184100992056628138705949198833136877723152388242146894941876940598112046675869478277 * (908940508401548360941568 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) / ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2))) = N3.frac (5666464615298497008511884293313140350710135808090130201873341572331821124615655864734440715793489761304371301790198547451705261776527712282825339) (601023447842202108535547458114264689981376463506403786622414616436399894859357849875000721230532149556462606417622122257627333154498580199289824541256187904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (601023447842202108535547458114264689981376463506403786622414616436399894859357849875000721230532149556462606417622122257627333154498580199289824541256187904 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (300511723921101054267773729057132344990688231753201893311207308218199947429678924937500360615266074778231303208811061128813666577249290099644912270628093952 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (5666464615298497008511884293313140350710135808090130201873341572331821124615655864734440715793489761304371301790198547451705261776527712282825339 : Int) * (300511723921101054267773729057132344990688231753201893311207308218199947429678924937500360615266074778231303208811061128813666577249290099644912270628093952 : Int) = (5666464615298497008511884293313140350710135808090130201873341572331821124615655864734440715793489761304371301790198547451705261776527712282825339 : Int) * 1 * 601023447842202108535547458114264689981376463506403786622414616436399894859357849875000721230532149556462606417622122257627333154498580199289824541256187904 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) / ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2)))) = N3.frac (5666464615298497008511884293313140350710135808090130201873341572331821124615655864734440715793489761304371301790198547451705261776527712282825339) (300511723921101054267773729057132344990688231753201893311207308218199947429678924937500360615266074778231303208811061128813666577249290099644912270628093952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G023082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G023082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G023082P02LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((826676576619 : Int) * 549755813888 - (413338288309 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082P02LogUp - q11EdgeS005G023082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (826676576618 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (413338288309 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (826676576618 : Int) = (1 : Int) * 1099511627776 * (413338288309 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P02LogUp - q11EdgeS005G023082P02LogDown) / q11EdgeS005G023082P02LogDown) = N3.frac (1) (826676576618) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (300511723921101054267773729057132344990688231753201893311207308218199947429678924937500360615266074778231303208811061128813666577249290099644912270628093952 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2689146066707868259178866592011675419425825393074084887258406384830629919311289683434737039602648116803345268549898316825576799337432 : Int) * 300511723921101054267773729057132344990688231753201893311207308218199947429678924937500360615266074778231303208811061128813666577249290099644912270628093952 - (5666464615298497008511884293313140350710135808090130201873341572331821124615655864734440715793489761304371301790198547451705261776527712282825339 : Int) * 9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015) * (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) = (-32997696208214485966830590560024768445874526585079211322389772655402188097174872290478397873243303595054607334951368325100876715368259130737683796364794596091 : Int) * 9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015 * 300511723921101054267773729057132344990688231753201893311207308218199947429678924937500360615266074778231303208811061128813666577249290099644912270628093952 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) / ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2))))) = N3.frac (-32997696208214485966830590560024768445874526585079211322389772655402188097174872290478397873243303595054607334951368325100876715368259130737683796364794596091) (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-32997696208214485966830590560024768445874526585079211322389772655402188097174872290478397873243303595054607334951368325100876715368259130737683796364794596091 : Int) * 1 + (0 : Int) * 115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520) * (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) = (-32997696208214485966830590560024768445874526585079211322389772655402188097174872290478397873243303595054607334951368325100876715368259130737683796364794596091 : Int) * 115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) / ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2))))) + ((q11EdgeS005G023082P02LogK : Rat) * L2.lo)) = N3.frac (-32997696208214485966830590560024768445874526585079211322389772655402188097174872290478397873243303595054607334951368325100876715368259130737683796364794596091) (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (300511723921101054267773729057132344990688231753201893311207308218199947429678924937500360615266074778231303208811061128813666577249290099644912270628093952 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2689146066707868259178866592011675419425825393074084887258406384830629919311289683434737039602648116803345268549898316825576799337432 : Int) * 300511723921101054267773729057132344990688231753201893311207308218199947429678924937500360615266074778231303208811061128813666577249290099644912270628093952 + (5666464615298497008511884293313140350710135808090130201873341572331821124615655864734440715793489761304371301790198547451705261776527712282825339 : Int) * 9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015) * (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) = (-32997696203851308213050747863470617540023408515032406750160372399959715086479370024524342857397784243893620218747002422722423833830446079169757457907019085061 : Int) * 9428723975287672208050181107010504657146909854610249340088388074512260949113273412796855644192032084590280133685289590672098975253015 * 300511723921101054267773729057132344990688231753201893311207308218199947429678924937500360615266074778231303208811061128813666577249290099644912270628093952 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) / ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2))))) = N3.frac (-32997696203851308213050747863470617540023408515032406750160372399959715086479370024524342857397784243893620218747002422722423833830446079169757457907019085061) (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (826676576618 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-32997696203851308213050747863470617540023408515032406750160372399959715086479370024524342857397784243893620218747002422722423833830446079169757457907019085061 : Int) * 826676576618 + (1 : Int) * 115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520) * (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) = (-32997696203711353825830839391561538734762588773152810576936525914835068605801810031943043069019972061128459215998631877338905840588577397252772633041645532421 : Int) * 115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 * 826676576618 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) / ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2))))) + ((q11EdgeS005G023082P02LogUp - q11EdgeS005G023082P02LogDown) / q11EdgeS005G023082P02LogDown)) = N3.frac (-32997696203711353825830839391561538734762588773152810576936525914835068605801810031943043069019972061128459215998631877338905840588577397252772633041645532421) (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-32997696203711353825830839391561538734762588773152810576936525914835068605801810031943043069019972061128459215998631877338905840588577397252772633041645532421 : Int) * 1 + (0 : Int) * 115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520) * (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Int) = (-32997696203711353825830839391561538734762588773152810576936525914835068605801810031943043069019972061128459215998631877338905840588577397252772633041645532421 : Int) * 115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) / ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2))))) + ((q11EdgeS005G023082P02LogUp - q11EdgeS005G023082P02LogDown) / q11EdgeS005G023082P02LogDown)) + ((q11EdgeS005G023082P02LogK : Rat) * L2.hi)) = N3.frac (-32997696203711353825830839391561538734762588773152810576936525914835068605801810031943043069019972061128459215998631877338905840588577397252772633041645532421) (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Nat) := by decide +kernel
  have hInt114 : (-313589344336 : Int) * 115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 ≤ (-32997696208214485966830590560024768445874526585079211322389772655402188097174872290478397873243303595054607334951368325100876715368259130737683796364794596091 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-32997696208214485966830590560024768445874526585079211322389772655402188097174872290478397873243303595054607334951368325100876715368259130737683796364794596091 : Int) * 1099511627776 < ((-313589344336 : Int)+1) * 115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) / ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2))))) + ((q11EdgeS005G023082P02LogK : Rat) * L2.lo))) = N3.frac (-313589344336) 1099511627776 := root129_rdn_cert (-313589344336 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 : Nat) := by decide +kernel
  have hInt118 : ((-313589344292 : Int)-1) * 115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 < (-32997696203711353825830839391561538734762588773152810576936525914835068605801810031943043069019972061128459215998631877338905840588577397252772633041645532421 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-32997696203711353825830839391561538734762588773152810576936525914835068605801810031943043069019972061128459215998631877338905840588577397252772633041645532421 : Int) * 1099511627776 ≤ (-313589344292 : Int) * 115697013709623905893092885686995952821414969224982728924814813664006979760426386100937638836877438789619051735392258534593261632240976688363291224191816171520 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) / ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2))))) + ((q11EdgeS005G023082P02LogUp - q11EdgeS005G023082P02LogDown) / q11EdgeS005G023082P02LogDown)) + ((q11EdgeS005G023082P02LogK : Rat) * L2.hi))) = N3.frac (-313589344292) 1099511627776 := root129_rup_cert (-313589344292 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082P02LogPositive.lo = N3.frac (-19599334021) (68719476736) := by simp only [q11EdgeS005G023082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082P02LogPositive.hi = N3.frac (-78397336073) (274877906944) := by simp only [q11EdgeS005G023082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-313589344336 : Int) * 68719476736 = (-19599334021 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) / ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2))))) + ((q11EdgeS005G023082P02LogK : Rat) * L2.lo))) = q11EdgeS005G023082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-313589344292 : Int) * 274877906944 = (-78397336073 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082P02LogY * q11EdgeS005G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P02LogY) * q11EdgeS005G023082P02LogP6) / ((1 : Rat) - (q11EdgeS005G023082P02LogY ^ 2))))) + ((q11EdgeS005G023082P02LogUp - q11EdgeS005G023082P02LogDown) / q11EdgeS005G023082P02LogDown)) + ((q11EdgeS005G023082P02LogK : Rat) * L2.hi))) = q11EdgeS005G023082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082P02LogValue : QI := ⟨((-19599334021 : Rat) / 68719476736), ((-78397336073 : Rat) / 274877906944)⟩
theorem q11EdgeS005G023082P02LogValue_exact : logI q11EdgeS005G023082P02LogArgument = q11EdgeS005G023082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082P02LogArgument q11EdgeS005G023082P02LogK q11EdgeS005G023082P02LogPositive q11EdgeS005G023082P02LogValue q11EdgeS005G023082P02LogK_exact q11EdgeS005G023082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P02LogArgument = N3.frac (780056434235081675517814674155165067114056281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (780056434235081675517814674155165067114056281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P02LogPositive.lo = N3.frac (-19599334021) (68719476736) := by simp only [q11EdgeS005G023082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082P02LogPositive.hi = N3.frac (-78397336073) (274877906944) := by simp only [q11EdgeS005G023082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082P02LogValue.lo = N3.frac (-19599334021) (68719476736) := by simp only [q11EdgeS005G023082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082P02LogValue.hi = N3.frac (-78397336073) (274877906944) := by simp only [q11EdgeS005G023082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-19599334021 : Int) * 68719476736 = (-19599334021 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P02LogPositive.lo = q11EdgeS005G023082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-78397336073 : Int) * 274877906944 = (-78397336073 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082P02LogPositive.hi = q11EdgeS005G023082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082P02AtanMagnitude : Rat := ((8160153411179210829659 : Rat) / 26710827964350000000000)
def q11EdgeS005G023082P02AtanReduced : Rat := ((8160153411179210829659 : Rat) / 26710827964350000000000)
def q11EdgeS005G023082P02AtanRatio : Rat := ((5929785680366843318636 : Rat) / 115003465268579210829659)
def q11EdgeS005G023082P02AtanDown : Rat := ((56692798695 : Rat) / 1099511627776)
def q11EdgeS005G023082P02AtanUp : Rat := ((7086599837 : Rat) / 137438953472)
def q11EdgeS005G023082P02AtanIndex : Nat := 1
theorem q11EdgeS005G023082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082P02AtanArgument = q11EdgeS005G023082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082P02AtanArgument = N3.frac (-8160153411179210829659) (26710827964350000000000) := by simp only [q11EdgeS005G023082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-8160153411179210829659 : Int) * 1 < (0 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G023082P02AtanArgument) = N3.frac (8160153411179210829659) (26710827964350000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-8160153411179210829659) (26710827964350000000000))
  have hBridge8 : q11EdgeS005G023082P02AtanMagnitude = N3.frac (8160153411179210829659) (26710827964350000000000) := by simp only [q11EdgeS005G023082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8160153411179210829659 : Int) * 26710827964350000000000 = (8160153411179210829659 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G023082P02AtanArgument) = q11EdgeS005G023082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G023082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082P02AtanMagnitude = q11EdgeS005G023082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G023082P02AtanMagnitude = N3.frac (8160153411179210829659) (26710827964350000000000) := by simp only [q11EdgeS005G023082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (8160153411179210829659 : Int) * 1 ≤ (1 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082P02AtanReduced = N3.frac (8160153411179210829659) (26710827964350000000000) := by simp only [q11EdgeS005G023082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8160153411179210829659 : Int) * 26710827964350000000000 = (8160153411179210829659 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082P02AtanMagnitude = q11EdgeS005G023082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082P02AtanIndex_exact : atIdx q11EdgeS005G023082P02AtanReduced = q11EdgeS005G023082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G023082P02AtanReduced = N3.frac (8160153411179210829659) (26710827964350000000000) := by simp only [q11EdgeS005G023082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 26710827964350000000000 ≤ (8160153411179210829659 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8160153411179210829659 : Int) * 8 < (3 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G023082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G023082P02AtanIndex]
theorem q11EdgeS005G023082P02AtanRatio_exact : (q11EdgeS005G023082P02AtanReduced - (q11EdgeS005G023082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082P02AtanReduced * ((q11EdgeS005G023082P02AtanIndex : Rat) / 4)) = q11EdgeS005G023082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G023082P02AtanReduced = N3.frac (8160153411179210829659) (26710827964350000000000) := by simp only [q11EdgeS005G023082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G023082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G023082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G023082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8160153411179210829659 : Int) * 4 - (1 : Int) * 26710827964350000000000) * (26710827964350000000000 : Int) = (1482446420091710829659 : Int) * 26710827964350000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082P02AtanReduced - ((q11EdgeS005G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1482446420091710829659) (26710827964350000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106843311857400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8160153411179210829659 : Int) * (1 : Int) * (106843311857400000000000 : Int) = (8160153411179210829659 : Int) * 26710827964350000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P02AtanReduced * ((q11EdgeS005G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (8160153411179210829659) (106843311857400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (106843311857400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (106843311857400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 106843311857400000000000 + (8160153411179210829659 : Int) * 1) * (106843311857400000000000 : Int) = (115003465268579210829659 : Int) * 1 * 106843311857400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082P02AtanReduced * ((q11EdgeS005G023082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (115003465268579210829659) (106843311857400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (106843311857400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (115003465268579210829659 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (115003465268579210829659 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1482446420091710829659 : Int) * 106843311857400000000000 * (115003465268579210829659 : Int) = (5929785680366843318636 : Int) * 26710827964350000000000 * (115003465268579210829659 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082P02AtanReduced - ((q11EdgeS005G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P02AtanReduced * ((q11EdgeS005G023082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5929785680366843318636) (115003465268579210829659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082P02AtanRatio = N3.frac (5929785680366843318636) (115003465268579210829659) := by simp only [q11EdgeS005G023082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (115003465268579210829659 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (115003465268579210829659 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5929785680366843318636 : Int) * 115003465268579210829659 = (5929785680366843318636 : Int) * 115003465268579210829659 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082P02AtanReduced - ((q11EdgeS005G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P02AtanReduced * ((q11EdgeS005G023082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082P02AtanDown_exact : rdn q11EdgeS005G023082P02AtanRatio = q11EdgeS005G023082P02AtanDown := by
  have hBridge1 : q11EdgeS005G023082P02AtanRatio = N3.frac (5929785680366843318636) (115003465268579210829659) := by simp only [q11EdgeS005G023082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (115003465268579210829659 : Nat) := by decide +kernel
  have hInt3 : (56692798695 : Int) * 115003465268579210829659 ≤ (5929785680366843318636 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5929785680366843318636 : Int) * 1099511627776 < ((56692798695 : Int)+1) * 115003465268579210829659 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082P02AtanRatio) = N3.frac (56692798695) 1099511627776 := root129_rdn_cert (56692798695 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (56692798695 : Int) * 1099511627776 = (56692798695 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082P02AtanRatio) = q11EdgeS005G023082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082P02AtanUp_exact : rup q11EdgeS005G023082P02AtanRatio = q11EdgeS005G023082P02AtanUp := by
  have hBridge1 : q11EdgeS005G023082P02AtanRatio = N3.frac (5929785680366843318636) (115003465268579210829659) := by simp only [q11EdgeS005G023082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (115003465268579210829659 : Nat) := by decide +kernel
  have hInt3 : ((56692798696 : Int)-1) * 115003465268579210829659 < (5929785680366843318636 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5929785680366843318636 : Int) * 1099511627776 ≤ (56692798696 : Int) * 115003465268579210829659 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082P02AtanRatio) = N3.frac (56692798696) 1099511627776 := root129_rup_cert (56692798696 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P02AtanUp = N3.frac (7086599837) (137438953472) := by simp only [q11EdgeS005G023082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (56692798696 : Int) * 137438953472 = (7086599837 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082P02AtanRatio) = q11EdgeS005G023082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082P02AtanH0 : Rat := ((198657313868948628960892435225780379938166239201064616469538903008161278601350130163918136285191536001939429349804248887977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G023082P02AtanH1 : Rat := ((164209139501926317394862421906854669187413839200080768243928203372379488715147332905572287971664597 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G023082P02AtanH2 : Rat := ((135789401510886985136044837758946056020152544122552399717646211942579568877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G023082P02AtanH3 : Rat := ((16043347058202895146813208781483972776421177199911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G023082P02AtanH4 : Rat := ((13269257354946074778440711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G023082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P02AtanP1 : Rat := ((3214073423871793703025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G023082P02AtanP2 : Rat := ((10330267974038954872222838669784041894150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G023082P02AtanP3 : Rat := ((33202239756832521391835771735825576438416298031292683455868140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G023082P02AtanP4 : Rat := ((106714436415454893213911222485747596638602831051177171557070250012819549856590187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G023082P02AtanP5 : Rat := ((342988034026369932422990442767692954736712037693209304710245217987252702867628493392424610960423482431640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G023082P02AtanP6 : Rat := ((1102388724870190089244153320168202337588239493600040155099164189595400718316665998729532932273595215780976136570855386894775390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G023082P02AtanH6_exact : hsum (-q11EdgeS005G023082P02AtanDown ^ 2) 6 0 = q11EdgeS005G023082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge8 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (-3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082P02AtanH5_exact : hsum (-q11EdgeS005G023082P02AtanDown ^ 2) 5 1 = q11EdgeS005G023082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge8 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (-3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3214073423871793703025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH6)) = q11EdgeS005G023082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P02AtanDown ^ 2) 5 0 q11EdgeS005G023082P02AtanH6 q11EdgeS005G023082P02AtanH5 q11EdgeS005G023082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5087f0a07ab067e6 : q11EdgeS005G023082P02AtanH4 = N3.frac (13269257354946074778440711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanH4_exact : hsum (-q11EdgeS005G023082P02AtanDown ^ 2) 4 2 = q11EdgeS005G023082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge8 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (-3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P02AtanH4 = N3.frac (13269257354946074778440711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5087f0a07ab067e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3214073423871793703025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3214073423871793703025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH5) = N3.frac (-3214073423871793703025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3214073423871793703025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13269257354946074778440711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH5)) = N3.frac (13269257354946074778440711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13269257354946074778440711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13269257354946074778440711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH5)) = q11EdgeS005G023082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P02AtanDown ^ 2) 4 1 q11EdgeS005G023082P02AtanH5 q11EdgeS005G023082P02AtanH4 q11EdgeS005G023082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f4e1a91286e2acc5 : q11EdgeS005G023082P02AtanH3 = N3.frac (16043347058202895146813208781483972776421177199911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanH3_exact : hsum (-q11EdgeS005G023082P02AtanDown ^ 2) 3 3 = q11EdgeS005G023082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge8 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (-3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P02AtanH3 = N3.frac (16043347058202895146813208781483972776421177199911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4e1a91286e2acc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P02AtanH4 = N3.frac (13269257354946074778440711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5087f0a07ab067e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3214073423871793703025 : Int) * (13269257354946074778440711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4738707491005279061046339770734348542011538975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH4) = N3.frac (-4738707491005279061046339770734348542011538975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4738707491005279061046339770734348542011538975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16043347058202895146813208781483972776421177199911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH4)) = N3.frac (16043347058202895146813208781483972776421177199911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16043347058202895146813208781483972776421177199911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16043347058202895146813208781483972776421177199911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH4)) = q11EdgeS005G023082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P02AtanDown ^ 2) 3 2 q11EdgeS005G023082P02AtanH4 q11EdgeS005G023082P02AtanH3 q11EdgeS005G023082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3b31ffe51d1d912c : q11EdgeS005G023082P02AtanH2 = N3.frac (135789401510886985136044837758946056020152544122552399717646211942579568877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanH2_exact : hsum (-q11EdgeS005G023082P02AtanDown ^ 2) 2 4 = q11EdgeS005G023082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge8 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (-3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P02AtanH2 = N3.frac (135789401510886985136044837758946056020152544122552399717646211942579568877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b31ffe51d1d912c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P02AtanH3 = N3.frac (16043347058202895146813208781483972776421177199911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4e1a91286e2acc5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3214073423871793703025 : Int) * (16043347058202895146813208781483972776421177199911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-51564495409721648373813959651733939712743187374052011543493111390430775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH3) = N3.frac (-51564495409721648373813959651733939712743187374052011543493111390430775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-51564495409721648373813959651733939712743187374052011543493111390430775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135789401510886985136044837758946056020152544122552399717646211942579568877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH3)) = N3.frac (135789401510886985136044837758946056020152544122552399717646211942579568877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135789401510886985136044837758946056020152544122552399717646211942579568877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135789401510886985136044837758946056020152544122552399717646211942579568877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH3)) = q11EdgeS005G023082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P02AtanDown ^ 2) 2 3 q11EdgeS005G023082P02AtanH3 q11EdgeS005G023082P02AtanH2 q11EdgeS005G023082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b73f4b8e857e47d4 : q11EdgeS005G023082P02AtanH1 = N3.frac (164209139501926317394862421906854669187413839200080768243928203372379488715147332905572287971664597) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanH1_exact : hsum (-q11EdgeS005G023082P02AtanDown ^ 2) 1 5 = q11EdgeS005G023082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge8 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (-3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P02AtanH1 = N3.frac (164209139501926317394862421906854669187413839200080768243928203372379488715147332905572287971664597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b73f4b8e857e47d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P02AtanH2 = N3.frac (135789401510886985136044837758946056020152544122552399717646211942579568877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b31ffe51d1d912c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3214073423871793703025 : Int) * (135789401510886985136044837758946056020152544122552399717646211942579568877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-87287421327919649851416489400281212331469673793831680664666809977143389987329815398597574150585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH2) = N3.frac (-87287421327919649851416489400281212331469673793831680664666809977143389987329815398597574150585) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-87287421327919649851416489400281212331469673793831680664666809977143389987329815398597574150585 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164209139501926317394862421906854669187413839200080768243928203372379488715147332905572287971664597 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH2)) = N3.frac (164209139501926317394862421906854669187413839200080768243928203372379488715147332905572287971664597) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164209139501926317394862421906854669187413839200080768243928203372379488715147332905572287971664597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164209139501926317394862421906854669187413839200080768243928203372379488715147332905572287971664597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH2)) = q11EdgeS005G023082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P02AtanDown ^ 2) 1 4 q11EdgeS005G023082P02AtanH2 q11EdgeS005G023082P02AtanH1 q11EdgeS005G023082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3a6ca652c3d9a3fa : q11EdgeS005G023082P02AtanH0 = N3.frac (198657313868948628960892435225780379938166239201064616469538903008161278601350130163918136285191536001939429349804248887977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanH0_exact : hsum (-q11EdgeS005G023082P02AtanDown ^ 2) 0 6 = q11EdgeS005G023082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge8 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (-3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P02AtanH0 = N3.frac (198657313868948628960892435225780379938166239201064616469538903008161278601350130163918136285191536001939429349804248887977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a6ca652c3d9a3fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P02AtanH1 = N3.frac (164209139501926317394862421906854669187413839200080768243928203372379488715147332905572287971664597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b73f4b8e857e47d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3214073423871793703025 : Int) * (164209139501926317394862421906854669187413839200080768243928203372379488715147332905572287971664597 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-175926743743332442613341018451534385221106846785594018421867445468588293946641822564555917379077018625114892097308101975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH1) = N3.frac (-175926743743332442613341018451534385221106846785594018421867445468588293946641822564555917379077018625114892097308101975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-175926743743332442613341018451534385221106846785594018421867445468588293946641822564555917379077018625114892097308101975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198657313868948628960892435225780379938166239201064616469538903008161278601350130163918136285191536001939429349804248887977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH1)) = N3.frac (198657313868948628960892435225780379938166239201064616469538903008161278601350130163918136285191536001939429349804248887977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198657313868948628960892435225780379938166239201064616469538903008161278601350130163918136285191536001939429349804248887977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198657313868948628960892435225780379938166239201064616469538903008161278601350130163918136285191536001939429349804248887977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P02AtanDown ^ 2)) * q11EdgeS005G023082P02AtanH1)) = q11EdgeS005G023082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P02AtanDown ^ 2) 0 5 q11EdgeS005G023082P02AtanH1 q11EdgeS005G023082P02AtanH0 q11EdgeS005G023082P02AtanH1_exact hBridge33
theorem q11EdgeS005G023082P02AtanP0_exact : (q11EdgeS005G023082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G023082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c7100e279124b746 : q11EdgeS005G023082P02AtanP1 = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanP1_exact : (q11EdgeS005G023082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G023082P02AtanP1 = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7100e279124b746
  have hBridge2 : q11EdgeS005G023082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge10 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3214073423871793703025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P02AtanP0 * (q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3214073423871793703025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3214073423871793703025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P02AtanP0 * (q11EdgeS005G023082P02AtanDown ^ 2)) = q11EdgeS005G023082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02AtanDown ^ 2) 0 q11EdgeS005G023082P02AtanP0 q11EdgeS005G023082P02AtanP1 q11EdgeS005G023082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4edfb2fee6b6e204 : q11EdgeS005G023082P02AtanP2 = N3.frac (10330267974038954872222838669784041894150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanP2_exact : (q11EdgeS005G023082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G023082P02AtanP2 = N3.frac (10330267974038954872222838669784041894150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4edfb2fee6b6e204
  have hBridge2 : q11EdgeS005G023082P02AtanP1 = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7100e279124b746
  have hBridge3 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge10 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3214073423871793703025 : Int) * (3214073423871793703025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10330267974038954872222838669784041894150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P02AtanP1 * (q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (10330267974038954872222838669784041894150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10330267974038954872222838669784041894150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10330267974038954872222838669784041894150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P02AtanP1 * (q11EdgeS005G023082P02AtanDown ^ 2)) = q11EdgeS005G023082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02AtanDown ^ 2) 1 q11EdgeS005G023082P02AtanP1 q11EdgeS005G023082P02AtanP2 q11EdgeS005G023082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a72e3d8a20d33a9 : q11EdgeS005G023082P02AtanP3 = N3.frac (33202239756832521391835771735825576438416298031292683455868140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanP3_exact : (q11EdgeS005G023082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G023082P02AtanP3 = N3.frac (33202239756832521391835771735825576438416298031292683455868140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a72e3d8a20d33a9
  have hBridge2 : q11EdgeS005G023082P02AtanP2 = N3.frac (10330267974038954872222838669784041894150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4edfb2fee6b6e204
  have hBridge3 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge10 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10330267974038954872222838669784041894150625 : Int) * (3214073423871793703025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (33202239756832521391835771735825576438416298031292683455868140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P02AtanP2 * (q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (33202239756832521391835771735825576438416298031292683455868140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33202239756832521391835771735825576438416298031292683455868140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (33202239756832521391835771735825576438416298031292683455868140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P02AtanP2 * (q11EdgeS005G023082P02AtanDown ^ 2)) = q11EdgeS005G023082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02AtanDown ^ 2) 2 q11EdgeS005G023082P02AtanP2 q11EdgeS005G023082P02AtanP3 q11EdgeS005G023082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_11836c1e55000e8b : q11EdgeS005G023082P02AtanP4 = N3.frac (106714436415454893213911222485747596638602831051177171557070250012819549856590187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanP4_exact : (q11EdgeS005G023082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G023082P02AtanP4 = N3.frac (106714436415454893213911222485747596638602831051177171557070250012819549856590187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11836c1e55000e8b
  have hBridge2 : q11EdgeS005G023082P02AtanP3 = N3.frac (33202239756832521391835771735825576438416298031292683455868140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a72e3d8a20d33a9
  have hBridge3 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge10 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33202239756832521391835771735825576438416298031292683455868140625 : Int) * (3214073423871793703025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (106714436415454893213911222485747596638602831051177171557070250012819549856590187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P02AtanP3 * (q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (106714436415454893213911222485747596638602831051177171557070250012819549856590187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106714436415454893213911222485747596638602831051177171557070250012819549856590187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (106714436415454893213911222485747596638602831051177171557070250012819549856590187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P02AtanP3 * (q11EdgeS005G023082P02AtanDown ^ 2)) = q11EdgeS005G023082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02AtanDown ^ 2) 3 q11EdgeS005G023082P02AtanP3 q11EdgeS005G023082P02AtanP4 q11EdgeS005G023082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1f05f5eb0dae9d7d : q11EdgeS005G023082P02AtanP5 = N3.frac (342988034026369932422990442767692954736712037693209304710245217987252702867628493392424610960423482431640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanP5_exact : (q11EdgeS005G023082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G023082P02AtanP5 = N3.frac (342988034026369932422990442767692954736712037693209304710245217987252702867628493392424610960423482431640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f05f5eb0dae9d7d
  have hBridge2 : q11EdgeS005G023082P02AtanP4 = N3.frac (106714436415454893213911222485747596638602831051177171557070250012819549856590187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11836c1e55000e8b
  have hBridge3 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge10 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106714436415454893213911222485747596638602831051177171557070250012819549856590187890625 : Int) * (3214073423871793703025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (342988034026369932422990442767692954736712037693209304710245217987252702867628493392424610960423482431640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P02AtanP4 * (q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (342988034026369932422990442767692954736712037693209304710245217987252702867628493392424610960423482431640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342988034026369932422990442767692954736712037693209304710245217987252702867628493392424610960423482431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (342988034026369932422990442767692954736712037693209304710245217987252702867628493392424610960423482431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P02AtanP4 * (q11EdgeS005G023082P02AtanDown ^ 2)) = q11EdgeS005G023082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02AtanDown ^ 2) 4 q11EdgeS005G023082P02AtanP4 q11EdgeS005G023082P02AtanP5 q11EdgeS005G023082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c17c500f944896f2 : q11EdgeS005G023082P02AtanP6 = N3.frac (1102388724870190089244153320168202337588239493600040155099164189595400718316665998729532932273595215780976136570855386894775390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanP6_exact : (q11EdgeS005G023082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G023082P02AtanP6 = N3.frac (1102388724870190089244153320168202337588239493600040155099164189595400718316665998729532932273595215780976136570855386894775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c17c500f944896f2
  have hBridge2 : q11EdgeS005G023082P02AtanP5 = N3.frac (342988034026369932422990442767692954736712037693209304710245217987252702867628493392424610960423482431640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f05f5eb0dae9d7d
  have hBridge3 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56692798695 : Int) * (56692798695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3214073423871793703025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P02AtanDown ^ 2) = (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanDown) := pow_two q11EdgeS005G023082P02AtanDown
  have hBridge10 : (q11EdgeS005G023082P02AtanDown ^ 2) = N3.frac (3214073423871793703025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (342988034026369932422990442767692954736712037693209304710245217987252702867628493392424610960423482431640625 : Int) * (3214073423871793703025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1102388724870190089244153320168202337588239493600040155099164189595400718316665998729532932273595215780976136570855386894775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P02AtanP5 * (q11EdgeS005G023082P02AtanDown ^ 2)) = N3.frac (1102388724870190089244153320168202337588239493600040155099164189595400718316665998729532932273595215780976136570855386894775390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1102388724870190089244153320168202337588239493600040155099164189595400718316665998729532932273595215780976136570855386894775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1102388724870190089244153320168202337588239493600040155099164189595400718316665998729532932273595215780976136570855386894775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P02AtanP5 * (q11EdgeS005G023082P02AtanDown ^ 2)) = q11EdgeS005G023082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P02AtanDown ^ 2) 5 q11EdgeS005G023082P02AtanP5 q11EdgeS005G023082P02AtanP6 q11EdgeS005G023082P02AtanP5_exact hBridge19
def q11EdgeS005G023082P02AtanSeries : QI := ⟨((13615453425221254311389001559350180803666375781550887189524133708053707400458015241999826654839809830840365918414920516565919457316600839663890938260725398265 : Rat) / (77 * 2 ^ 520)), ((13615453425461629690118357396268695892594434852156138046313027652657237330259780187171212368613095581297684587658869017696034495463483886868405725709290210567 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS005G023082P02AtanShifted : QI := ⟨((37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997 : Rat) / (36716461181640625 * 2 ^ 520)), ((37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G023082P02AtanPositive : QI := ⟨((37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997 : Rat) / (36716461181640625 * 2 ^ 520)), ((37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G023082P02AtanValue : QI := ⟨((-40749940729 : Rat) / 137438953472), ((-162999762915 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7d71a4d51464213f : q11EdgeS005G023082P02AtanSeries.lo = N3.frac (13615453425221254311389001559350180803666375781550887189524133708053707400458015241999826654839809830840365918414920516565919457316600839663890938260725398265) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c0a5c11149765aa : q11EdgeS005G023082P02AtanSeries.hi = N3.frac (13615453425461629690118357396268695892594434852156138046313027652657237330259780187171212368613095581297684587658869017696034495463483886868405725709290210567) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanSeries_exact : atser q11EdgeS005G023082P02AtanRatio = q11EdgeS005G023082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082P02AtanRatio q11EdgeS005G023082P02AtanDown q11EdgeS005G023082P02AtanUp q11EdgeS005G023082P02AtanH0 q11EdgeS005G023082P02AtanP6 q11EdgeS005G023082P02AtanSeries
    q11EdgeS005G023082P02AtanDown_exact q11EdgeS005G023082P02AtanUp_exact q11EdgeS005G023082P02AtanH0_exact q11EdgeS005G023082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P02AtanDown = N3.frac (56692798695) (1099511627776) := by simp only [q11EdgeS005G023082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P02AtanUp = N3.frac (7086599837) (137438953472) := by simp only [q11EdgeS005G023082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P02AtanH0 = N3.frac (198657313868948628960892435225780379938166239201064616469538903008161278601350130163918136285191536001939429349804248887977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a6ca652c3d9a3fa
  have hBridge7 : q11EdgeS005G023082P02AtanP6 = N3.frac (1102388724870190089244153320168202337588239493600040155099164189595400718316665998729532932273595215780976136570855386894775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c17c500f944896f2
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (56692798695 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G023082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (56692798695 : Int) * (198657313868948628960892435225780379938166239201064616469538903008161278601350130163918136285191536001939429349804248887977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (11262439104461736232976121857803493954115075146471173931194950627712817309840154084595058252875938860075797197711627019861757666790015 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanH0) = N3.frac (11262439104461736232976121857803493954115075146471173931194950627712817309840154084595058252875938860075797197711627019861757666790015) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56692798695 : Int) * (1102388724870190089244153320168202337588239493600040155099164189595400718316665998729532932273595215780976136570855386894775390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (62497502062703426735902868886011778664918493410115817356953493163484866421385144729524536280760002232185967321210332053181842367943115234375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanP6) = N3.frac (62497502062703426735902868886011778664918493410115817356953493163484866421385144729524536280760002232185967321210332053181842367943115234375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (62497502062703426735902868886011778664918493410115817356953493163484866421385144729524536280760002232185967321210332053181842367943115234375 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4807500158669494364300220683539367589609114877701216719765653320268066647798857286886502790827692479398920563170025542552449412918701171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanP6) / (13 : Rat)) = N3.frac (4807500158669494364300220683539367589609114877701216719765653320268066647798857286886502790827692479398920563170025542552449412918701171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : ((11262439104461736232976121857803493954115075146471173931194950627712817309840154084595058252875938860075797197711627019861757666790015 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (4807500158669494364300220683539367589609114877701216719765653320268066647798857286886502790827692479398920563170025542552449412918701171875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (13615453425221254311389001559350180803666375781550887189524133708053707400458015241999826654839809830840365918414920516565919457316600839663890938260725398265 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanH0) - ((q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanP6) / (13 : Rat))) = N3.frac (13615453425221254311389001559350180803666375781550887189524133708053707400458015241999826654839809830840365918414920516565919457316600839663890938260725398265) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt37 : ((11262439104461736232976121857803493954115075146471173931194950627712817309840154084595058252875938860075797197711627019861757666790015 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (4807500158669494364300220683539367589609114877701216719765653320268066647798857286886502790827692479398920563170025542552449412918701171875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (13615453425221255051744025994452312905900361046613495989327824874041082244368626563282090415863832011361795705879562343999686185500534392741100527740705867015 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanH0) + ((q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanP6) / (13 : Rat))) = N3.frac (13615453425221255051744025994452312905900361046613495989327824874041082244368626563282090415863832011361795705879562343999686185500534392741100527740705867015) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((7086599837 : Int) * 1099511627776 - (56692798695 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G023082P02AtanUp - q11EdgeS005G023082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt47 : ((13615453425221255051744025994452312905900361046613495989327824874041082244368626563282090415863832011361795705879562343999686185500534392741100527740705867015 : Int) * 1099511627776 + (1 : Int) * ((77 * 2 ^ 520 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (13615453425461629690118357396268695892594434852156138046313027652657237330259780187171212368613095581297684587658869017696034495463483886868405725709290210567 : Int) * ((77 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanH0) + ((q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P02AtanUp - q11EdgeS005G023082P02AtanDown)) = N3.frac (13615453425461629690118357396268695892594434852156138046313027652657237330259780187171212368613095581297684587658869017696034495463483886868405725709290210567) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G023082P02AtanSeries.lo = N3.frac (13615453425221254311389001559350180803666375781550887189524133708053707400458015241999826654839809830840365918414920516565919457316600839663890938260725398265) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d71a4d51464213f
  have hBridge52 : q11EdgeS005G023082P02AtanSeries.hi = N3.frac (13615453425461629690118357396268695892594434852156138046313027652657237330259780187171212368613095581297684587658869017696034495463483886868405725709290210567) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c0a5c11149765aa
  have hInt53 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt54 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt55 : (13615453425221254311389001559350180803666375781550887189524133708053707400458015241999826654839809830840365918414920516565919457316600839663890938260725398265 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (13615453425221254311389001559350180803666375781550887189524133708053707400458015241999826654839809830840365918414920516565919457316600839663890938260725398265 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanH0) - ((q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanP6) / (13 : Rat))) = q11EdgeS005G023082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt58 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt59 : (13615453425461629690118357396268695892594434852156138046313027652657237330259780187171212368613095581297684587658869017696034495463483886868405725709290210567 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (13615453425461629690118357396268695892594434852156138046313027652657237330259780187171212368613095581297684587658869017696034495463483886868405725709290210567 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanH0) + ((q11EdgeS005G023082P02AtanDown * q11EdgeS005G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P02AtanUp - q11EdgeS005G023082P02AtanDown)) = q11EdgeS005G023082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_15b3b101631e6b9d : q11EdgeS005G023082P02AtanShifted.lo = N3.frac (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b96c8260d13a88b : q11EdgeS005G023082P02AtanShifted.hi = N3.frac (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanShifted_exact : atanS q11EdgeS005G023082P02AtanReduced = q11EdgeS005G023082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082P02AtanReduced q11EdgeS005G023082P02AtanRatio q11EdgeS005G023082P02AtanIndex q11EdgeS005G023082P02AtanSeries q11EdgeS005G023082P02AtanShifted
    q11EdgeS005G023082P02AtanIndex_exact q11EdgeS005G023082P02AtanRatio_exact q11EdgeS005G023082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P02AtanSeries.lo = N3.frac (13615453425221254311389001559350180803666375781550887189524133708053707400458015241999826654839809830840365918414920516565919457316600839663890938260725398265) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d71a4d51464213f
  have hBridge9 : q11EdgeS005G023082P02AtanSeries.hi = N3.frac (13615453425461629690118357396268695892594434852156138046313027652657237330259780187171212368613095581297684587658869017696034495463483886868405725709290210567) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c0a5c11149765aa
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (13615453425221254311389001559350180803666375781550887189524133708053707400458015241999826654839809830840365918414920516565919457316600839663890938260725398265 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997 : Int) * 1000000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G023082P02AtanSeries.lo) = N3.frac (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (13615453425461629690118357396268695892594434852156138046313027652657237330259780187171212368613095581297684587658869017696034495463483886868405725709290210567 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699 : Int) * 1000000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G023082P02AtanSeries.hi) = N3.frac (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082P02AtanShifted.lo = N3.frac (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15b3b101631e6b9d
  have hBridge21 : q11EdgeS005G023082P02AtanShifted.hi = N3.frac (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b96c8260d13a88b
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G023082P02AtanSeries.lo) = q11EdgeS005G023082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G023082P02AtanSeries.hi) = q11EdgeS005G023082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0e13058cc1097c68 : q11EdgeS005G023082P02AtanPositive.lo = N3.frac (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_874af3f7925db40a : q11EdgeS005G023082P02AtanPositive.hi = N3.frac (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P02AtanPositive_exact : atanP q11EdgeS005G023082P02AtanMagnitude = q11EdgeS005G023082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082P02AtanMagnitude q11EdgeS005G023082P02AtanReduced q11EdgeS005G023082P02AtanShifted q11EdgeS005G023082P02AtanPositive
    q11EdgeS005G023082P02AtanReduced_exact q11EdgeS005G023082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P02AtanMagnitude = N3.frac (8160153411179210829659) (26710827964350000000000) := by simp only [q11EdgeS005G023082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (8160153411179210829659 : Int) * 1 ≤ (1 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P02AtanShifted.lo = N3.frac (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15b3b101631e6b9d
  have hBridge10 : q11EdgeS005G023082P02AtanShifted.hi = N3.frac (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b96c8260d13a88b
  have hBridge11 : q11EdgeS005G023082P02AtanPositive.lo = N3.frac (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e13058cc1097c68
  have hBridge12 : q11EdgeS005G023082P02AtanPositive.hi = N3.frac (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_874af3f7925db40a
  have hInt13 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt14 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt15 : (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G023082P02AtanShifted.lo = q11EdgeS005G023082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt19 : (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G023082P02AtanShifted.hi = q11EdgeS005G023082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G023082P02AtanValue_exact : atanI q11EdgeS005G023082P02AtanArgument = q11EdgeS005G023082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082P02AtanArgument q11EdgeS005G023082P02AtanMagnitude q11EdgeS005G023082P02AtanPositive q11EdgeS005G023082P02AtanValue
    q11EdgeS005G023082P02AtanMagnitude_exact q11EdgeS005G023082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P02AtanArgument = N3.frac (-8160153411179210829659) (26710827964350000000000) := by simp only [q11EdgeS005G023082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-8160153411179210829659 : Int) * 1 < (0 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P02AtanPositive.lo = N3.frac (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e13058cc1097c68
  have hBridge10 : q11EdgeS005G023082P02AtanPositive.hi = N3.frac (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_874af3f7925db40a
  have hBridge11 : (-q11EdgeS005G023082P02AtanPositive.hi) = N3.frac (-37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699) (((36716461181640625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : (-325999525832 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (-37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64400718299718818939666480181588706495252938494925570735304316202561213713407525891940238157495959182726152848453900938835376537389201371795838645124183398909345755694104576 rfl
  have hInt14 : (-37365922037099682660182764793716562156397817939572009200322989319172089387649125583789217050352433057609569803679957277934079228976079566995042656291146561110661285602955699 : Int) * 1099511627776 < ((-325999525832 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 61624820104282643055841323146273860865087780277732423659802401469139937448172444471065660397051350867582984490457161795019487839627386260757309667066792601090654244305895423 rfl
  have hBridge15 : (rdn (-q11EdgeS005G023082P02AtanPositive.hi)) = N3.frac (-325999525832) 1099511627776 := root129_rdn_cert (-325999525832 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G023082P02AtanPositive.lo) = N3.frac (-37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997) (((36716461181640625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((-325999525830 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (-37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64401106736106959714354012978769545217854463432776547255891162965774345398732223601066431950368245856987964070483719419958418352722891810094287505967107934050639849170403327 rfl
  have hInt19 : (-37365922036985062747435407779657222615448156001794242908457335106833372667866707031615281856863880360203394303966593391166040072003181525616366632557748603368176143763729997 : Int) * 1099511627776 ≤ (-325999525830 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61624431667894502281153790349093022142486255339881447139215554705926805762847746761939466604179064193321173268427343313896446024293695822458860806223868065949360150829596672 rfl
  have hBridge20 : (rup (-q11EdgeS005G023082P02AtanPositive.lo)) = N3.frac (-325999525830) 1099511627776 := root129_rup_cert (-325999525830 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G023082P02AtanValue.lo = N3.frac (-40749940729) (137438953472) := by simp only [q11EdgeS005G023082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G023082P02AtanValue.hi = N3.frac (-162999762915) (549755813888) := by simp only [q11EdgeS005G023082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-325999525832 : Int) * 137438953472 = (-40749940729 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G023082P02AtanPositive.hi)) = q11EdgeS005G023082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-325999525830 : Int) * 549755813888 = (-162999762915 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G023082P02AtanPositive.lo)) = q11EdgeS005G023082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G023082P02 : EV := ⟨⟨((47932918427 : Rat) / 1099511627776), ((47932918435 : Rat) / 1099511627776)⟩, ⟨((-19599334021 : Rat) / 137438953472), ((-78397336073 : Rat) / 549755813888)⟩, ⟨((-40749940729 : Rat) / 137438953472), ((-162999762915 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G023082P02AtU_exact : edge q11EdgeS005G023082P02U q11EdgeS005G023082Y = q11EdgeS005G023082P02 := by
  refine q11Edge082_exact q11EdgeS005G023082P02U q11EdgeS005G023082Y q11EdgeS005G023082P02LogArgument q11EdgeS005G023082P02AtanArgument q11EdgeS005G023082P02LogValue q11EdgeS005G023082P02AtanValue q11EdgeS005G023082P02
    q11EdgeS005G023082P02LogArgument_exact q11EdgeS005G023082P02AtanArgument_exact q11EdgeS005G023082P02LogValue_exact q11EdgeS005G023082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P02U = N3.frac (-8160153411179210829659) (32210325147922502045000) := by simp only [q11EdgeS005G023082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-8160153411179210829659 : Int) * 1 < (0 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge19 : q11EdgeS005G023082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082P02LogValue.lo = N3.frac (-19599334021) (68719476736) := by simp only [q11EdgeS005G023082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082P02LogValue.hi = N3.frac (-78397336073) (274877906944) := by simp only [q11EdgeS005G023082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-19599334021 : Int) * (137438953472 : Int) = (-19599334021 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.lo) = N3.frac (-19599334021) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-78397336073 : Int) * (549755813888 : Int) = (-78397336073 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.hi) = N3.frac (-78397336073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082P02AtanValue.lo = N3.frac (-40749940729) (137438953472) := by simp only [q11EdgeS005G023082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082P02AtanValue.hi = N3.frac (-162999762915) (549755813888) := by simp only [q11EdgeS005G023082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-78397336073 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-628153149961 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.hi) - (1 : Rat)) = N3.frac (-628153149961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-8160153411179210829659 : Int) * (-628153149961 : Int) * (17707813517293249104098319400960000 : Int) = (5125826069397220514128425053493299 : Int) * 32210325147922502045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.hi) - (1 : Rat))) = N3.frac (5125826069397220514128425053493299) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6917114655192675431288406016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (-40749940729 : Int) * (6917114655192675431288406016 : Int) = (-1700726025577778476579921875 : Int) * 6442065029584500409 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082P02AtanValue.lo) = N3.frac (-1700726025577778476579921875) (6917114655192675431288406016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6917114655192675431288406016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5125826069397220514128425053493299 : Int) * 6917114655192675431288406016 + (-1700726025577778476579921875 : Int) * 17707813517293249104098319400960000) * (17707813517293249104098319400960000 : Int) = (771967443918107614083825053493299 : Int) * 17707813517293249104098319400960000 * 6917114655192675431288406016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P02AtanValue.lo)) = N3.frac (771967443918107614083825053493299) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-19599334021 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-157038287493 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.lo) - (1 : Rat)) = N3.frac (-157038287493) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-8160153411179210829659 : Int) * (-157038287493 : Int) * (4426953379323312276024579850240000 : Int) = (1281456517371745550412849093154887 : Int) * 32210325147922502045000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.lo) - (1 : Rat))) = N3.frac (1281456517371745550412849093154887) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (-162999762915 : Int) * (27668458620770701725153624064 : Int) = (-6802904102269378237625390625 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082P02AtanValue.hi) = N3.frac (-6802904102269378237625390625) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1281456517371745550412849093154887 : Int) * 27668458620770701725153624064 + (-6802904102269378237625390625 : Int) * 4426953379323312276024579850240000) * (4426953379323312276024579850240000 : Int) = (192991861008645032392786593154887 : Int) * 4426953379323312276024579850240000 * 27668458620770701725153624064 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P02AtanValue.hi)) = N3.frac (192991861008645032392786593154887) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17707813517293249104098319400960000 : Nat) := by decide +kernel
  have hInt79 : (47932918427 : Int) * 17707813517293249104098319400960000 ≤ (771967443918107614083825053493299 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (771967443918107614083825053493299 : Int) * 1099511627776 < ((47932918427 : Int)+1) * 17707813517293249104098319400960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P02AtanValue.lo))) = N3.frac (47932918427) 1099511627776 := root129_rdn_cert (47932918427 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4426953379323312276024579850240000 : Nat) := by decide +kernel
  have hInt83 : ((47932918435 : Int)-1) * 4426953379323312276024579850240000 < (192991861008645032392786593154887 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (192991861008645032392786593154887 : Int) * 1099511627776 ≤ (47932918435 : Int) * 4426953379323312276024579850240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P02AtanValue.hi))) = N3.frac (47932918435) 1099511627776 := root129_rup_cert (47932918435 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082P02.g.lo = N3.frac (47932918427) (1099511627776) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (47932918427 : Int) * 1099511627776 = (47932918427 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P02AtanValue.lo))) = q11EdgeS005G023082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082P02.g.hi = N3.frac (47932918435) (1099511627776) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (47932918435 : Int) * 1099511627776 = (47932918435 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P02AtanValue.hi))) = q11EdgeS005G023082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082P02.l.lo = N3.frac (-19599334021) (137438953472) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-19599334021 : Int) * 137438953472 = (-19599334021 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.lo) = q11EdgeS005G023082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082P02.l.hi = N3.frac (-78397336073) (549755813888) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-78397336073 : Int) * 549755813888 = (-78397336073 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P02LogValue.hi) = q11EdgeS005G023082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082P02.a.lo = N3.frac (-40749940729) (137438953472) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-40749940729 : Int) * 137438953472 = (-40749940729 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082P02AtanValue.lo = q11EdgeS005G023082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082P02.a.hi = N3.frac (-162999762915) (549755813888) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-162999762915 : Int) * 549755813888 = (-162999762915 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082P02AtanValue.hi = q11EdgeS005G023082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082P02_exact : edge (q11EdgeS005G023082X - pinnedEdge 2) q11EdgeS005G023082Y = q11EdgeS005G023082P02 := by
  rw [q11EdgeS005G023082P02U_exact]
  exact q11EdgeS005G023082P02AtU_exact

end Li2Lean.P0.Q11Data
end
