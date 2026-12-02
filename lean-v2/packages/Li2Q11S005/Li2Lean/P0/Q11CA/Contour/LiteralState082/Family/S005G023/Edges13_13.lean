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

def q11EdgeS005G023082F04U : Rat := ((152891472328433299395341 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082F04LogArgument : Rat := ((24089270641297187269480145515613698876212506281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082F04AtanArgument : Rat := ((152891472328433299395341 : Rat) / 26710827964350000000000)
theorem q11EdgeS005G023082F04U_exact : q11EdgeS005G023082X + frequencyEdge 4 = q11EdgeS005G023082F04U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 2 + (9 : Int) * 32210325147922502045000) * (32210325147922502045000 : Int) = (152891472328433299395341 : Int) * 32210325147922502045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X + frequencyEdge 4) = N3.frac (152891472328433299395341) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082F04U = N3.frac (152891472328433299395341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (152891472328433299395341 : Int) * 32210325147922502045000 = (152891472328433299395341 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X + frequencyEdge 4) = q11EdgeS005G023082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082F04LogArgument_exact : q11EdgeS005G023082F04U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082F04LogArgument := by
  have hBridge1 : q11EdgeS005G023082F04U = N3.frac (152891472328433299395341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (152891472328433299395341 : Int) * (152891472328433299395341 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (23375802310756085304609223015613698876212506281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F04U * q11EdgeS005G023082F04U) = N3.frac (23375802310756085304609223015613698876212506281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04U ^ 2) = (q11EdgeS005G023082F04U * q11EdgeS005G023082F04U) := pow_two q11EdgeS005G023082F04U
  have hBridge8 : (q11EdgeS005G023082F04U ^ 2) = N3.frac (23375802310756085304609223015613698876212506281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23375802310756085304609223015613698876212506281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (24089270641297187269480145515613698876212506281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082F04U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (24089270641297187269480145515613698876212506281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082F04LogArgument = N3.frac (24089270641297187269480145515613698876212506281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24089270641297187269480145515613698876212506281 : Int) * 1037505046134888753246295861253029182025000000 = (24089270641297187269480145515613698876212506281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082F04U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082F04AtanArgument_exact : q11EdgeS005G023082F04U / q11EdgeS005G023082Y = q11EdgeS005G023082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G023082F04U = N3.frac (152891472328433299395341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (152891472328433299395341 : Int) * 6442065029584500409 * (26710827964350000000000 : Int) = (152891472328433299395341 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F04U / q11EdgeS005G023082Y) = N3.frac (152891472328433299395341) (26710827964350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082F04AtanArgument = N3.frac (152891472328433299395341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152891472328433299395341 : Int) * 26710827964350000000000 = (152891472328433299395341 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082F04U / q11EdgeS005G023082Y) = q11EdgeS005G023082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082F04LogK : Int := 5
def q11EdgeS005G023082F04LogDown : Rat := ((398890125785 : Rat) / 549755813888)
def q11EdgeS005G023082F04LogUp : Rat := ((797780251571 : Rat) / 1099511627776)
def q11EdgeS005G023082F04LogY : Rat := ((-150865688103 : Rat) / 948645939673)
theorem q11EdgeS005G023082F04LogK_exact : logRed q11EdgeS005G023082F04LogArgument = q11EdgeS005G023082F04LogK := by
  have hBridge1 : q11EdgeS005G023082F04LogArgument = N3.frac (24089270641297187269480145515613698876212506281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-486882814794668055515259003173639827854459879 : Int) * 24089270641297187269480145515613698876212506281 + (11304669736189851939066270488118308294541967606 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082F04LogArgument.num = (24089270641297187269480145515613698876212506281 : Int) ∧ q11EdgeS005G023082F04LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (-486882814794668055515259003173639827854459879) (11304669736189851939066270488118308294541967606) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 154 ≤ 24089270641297187269480145515613698876212506281 := by decide +kernel
  have hInt6 : (24089270641297187269480145515613698876212506281 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 24089270641297187269480145515613698876212506281 = 154 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hInt9 : (1037505046134888753246295861253029182025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1037505046134888753246295861253029182025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (33200161476316440103881467560096933824800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24089270641297187269480145515613698876212506281 : Int) * 1 * (33200161476316440103881467560096933824800000000 : Int) = (24089270641297187269480145515613698876212506281 : Int) * 1037505046134888753246295861253029182025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F04LogArgument / pow2z (5 : Int)) = N3.frac (24089270641297187269480145515613698876212506281) (33200161476316440103881467560096933824800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (33200161476316440103881467560096933824800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (24089270641297187269480145515613698876212506281 : Int) * 3 ≤ (4 : Int) * 33200161476316440103881467560096933824800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (33200161476316440103881467560096933824800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 33200161476316440103881467560096933824800000000 ≤ (24089270641297187269480145515613698876212506281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (154 : Int) - 149 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24089270641297187269480145515613698876212506281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G023082F04LogDown_exact : rdn (q11EdgeS005G023082F04LogArgument / pow2z q11EdgeS005G023082F04LogK) = q11EdgeS005G023082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G023082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F04LogArgument = N3.frac (24089270641297187269480145515613698876212506281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (33200161476316440103881467560096933824800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24089270641297187269480145515613698876212506281 : Int) * 1 * (33200161476316440103881467560096933824800000000 : Int) = (24089270641297187269480145515613698876212506281 : Int) * 1037505046134888753246295861253029182025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F04LogArgument / pow2z q11EdgeS005G023082F04LogK) = N3.frac (24089270641297187269480145515613698876212506281) (33200161476316440103881467560096933824800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33200161476316440103881467560096933824800000000 : Nat) := by decide +kernel
  have hInt17 : (797780251570 : Int) * 33200161476316440103881467560096933824800000000 ≤ (24089270641297187269480145515613698876212506281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (24089270641297187269480145515613698876212506281 : Int) * 1099511627776 < ((797780251570 : Int)+1) * 33200161476316440103881467560096933824800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082F04LogArgument / pow2z q11EdgeS005G023082F04LogK)) = N3.frac (797780251570) 1099511627776 := root129_rdn_cert (797780251570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082F04LogDown = N3.frac (398890125785) (549755813888) := by simp only [q11EdgeS005G023082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (797780251570 : Int) * 549755813888 = (398890125785 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082F04LogArgument / pow2z q11EdgeS005G023082F04LogK)) = q11EdgeS005G023082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082F04LogUp_exact : rup (q11EdgeS005G023082F04LogArgument / pow2z q11EdgeS005G023082F04LogK) = q11EdgeS005G023082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G023082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F04LogArgument = N3.frac (24089270641297187269480145515613698876212506281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (33200161476316440103881467560096933824800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24089270641297187269480145515613698876212506281 : Int) * 1 * (33200161476316440103881467560096933824800000000 : Int) = (24089270641297187269480145515613698876212506281 : Int) * 1037505046134888753246295861253029182025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F04LogArgument / pow2z q11EdgeS005G023082F04LogK) = N3.frac (24089270641297187269480145515613698876212506281) (33200161476316440103881467560096933824800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33200161476316440103881467560096933824800000000 : Nat) := by decide +kernel
  have hInt17 : ((797780251571 : Int)-1) * 33200161476316440103881467560096933824800000000 < (24089270641297187269480145515613698876212506281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (24089270641297187269480145515613698876212506281 : Int) * 1099511627776 ≤ (797780251571 : Int) * 33200161476316440103881467560096933824800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082F04LogArgument / pow2z q11EdgeS005G023082F04LogK)) = N3.frac (797780251571) 1099511627776 := root129_rup_cert (797780251571 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082F04LogUp = N3.frac (797780251571) (1099511627776) := by simp only [q11EdgeS005G023082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (797780251571 : Int) * 1099511627776 = (797780251571 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082F04LogArgument / pow2z q11EdgeS005G023082F04LogK)) = q11EdgeS005G023082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082F04LogY_exact : logCoordinate q11EdgeS005G023082F04LogDown = q11EdgeS005G023082F04LogY := by
  have hBridge1 : q11EdgeS005G023082F04LogDown = N3.frac (398890125785) (549755813888) := by simp only [q11EdgeS005G023082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((398890125785 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-150865688103 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082F04LogDown - (1 : Rat)) = N3.frac (-150865688103) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((398890125785 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (948645939673 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082F04LogDown + (1 : Rat)) = N3.frac (948645939673) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-150865688103 : Int) * 549755813888 * (948645939673 : Int) = (-150865688103 : Int) * 549755813888 * (948645939673 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082F04LogDown - (1 : Rat)) / (q11EdgeS005G023082F04LogDown + (1 : Rat))) = N3.frac (-150865688103) (948645939673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082F04LogDown = ((q11EdgeS005G023082F04LogDown - (1 : Rat)) / (q11EdgeS005G023082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082F04LogDown = N3.frac (-150865688103) (948645939673) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-150865688103 : Int) * 948645939673 = (-150865688103 : Int) * 948645939673 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082F04LogDown = q11EdgeS005G023082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082F04LogH0 : Rat := ((229194565016950439388900644186589310690375409787614593966885771154705576262962912768888384402457346618702195459524346367308 : Rat) / 227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865)
def q11EdgeS005G023082F04LogH1 : Rat := ((256421481293816551843474634346138382557200972616687174799644517854035301395263713921720134046250081 : Rat) / 757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555)
def q11EdgeS005G023082F04LogH2 : Rat := ((57153912656204706663525072679505571762000735261149653206345675075553751648 : Rat) / 280598692370119157962490329032412291900592510804466509991957795345199389265)
def q11EdgeS005G023082F04LogH3 : Rat := ((9087464584560618424809742612192302805411927147351 : Rat) / 62360176260586878600466253045257785311016929290157)
def q11EdgeS005G023082F04LogH4 : Rat := ((10104064410059885790463700 : Rat) / 89092982766948846379345971)
def q11EdgeS005G023082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082F04LogP1 : Rat := ((22760455846791675738609 : Rat) / 899929118858069155346929)
def q11EdgeS005G023082F04LogP2 : Rat := ((518038350353753377102545914391530105693254881 : Rat) / 809872418968660761045016273315036172870349731041)
def q11EdgeS005G023082F04LogP3 : Rat := ((11790789000171400613559979319949203072121290818262851719904969400529 : Rat) / 728827772389919890811663192291979978962577950141471454524565702195323089)
def q11EdgeS005G023082F04LogP4 : Rat := ((268363732437238131687402784392715075894947744096079401797924948478383806179987340030324161 : Rat) / 655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681)
def q11EdgeS005G023082F04LogP5 : Rat := ((6108080883017973518551783098227493215800482949204144653330485783743562622151196552027307543720271318617373232049 : Rat) / 590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649)
def q11EdgeS005G023082F04LogP6 : Rat := ((139022705246562896937941888182097825649794654801166179190315600373775552232830249842425568449907302718543264572405863934595817625479841 : Rat) / 531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921)
theorem q11EdgeS005G023082F04LogH6_exact : hsum (q11EdgeS005G023082F04LogY ^ 2) 6 0 = q11EdgeS005G023082F04LogH6 := by
  have hBridge1 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge8 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082F04LogH5_exact : hsum (q11EdgeS005G023082F04LogY ^ 2) 5 1 = q11EdgeS005G023082F04LogH5 := by
  have hBridge1 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge8 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22760455846791675738609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 899929118858069155346929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH6)) = q11EdgeS005G023082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 5 0 q11EdgeS005G023082F04LogH6 q11EdgeS005G023082F04LogH5 q11EdgeS005G023082F04LogH6_exact hBridge32
theorem q11EdgeS005G023082F04LogH4_exact : hsum (q11EdgeS005G023082F04LogY ^ 2) 4 2 = q11EdgeS005G023082F04LogH4 := by
  have hBridge1 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge8 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F04LogH4 = N3.frac (10104064410059885790463700) (89092982766948846379345971) := by simp only [q11EdgeS005G023082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9899220307438760708816219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22760455846791675738609 : Int) * (1 : Int) * (9899220307438760708816219 : Int) = (22760455846791675738609 : Int) * 899929118858069155346929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH5) = N3.frac (22760455846791675738609) (9899220307438760708816219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9899220307438760708816219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (89092982766948846379345971 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9899220307438760708816219 + (22760455846791675738609 : Int) * 9) * (89092982766948846379345971 : Int) = (10104064410059885790463700 : Int) * 9 * 9899220307438760708816219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH5)) = N3.frac (10104064410059885790463700) (89092982766948846379345971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89092982766948846379345971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89092982766948846379345971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10104064410059885790463700 : Int) * 89092982766948846379345971 = (10104064410059885790463700 : Int) * 89092982766948846379345971 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH5)) = q11EdgeS005G023082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 4 1 q11EdgeS005G023082F04LogH5 q11EdgeS005G023082F04LogH4 q11EdgeS005G023082F04LogH5_exact hBridge32
theorem q11EdgeS005G023082F04LogH3_exact : hsum (q11EdgeS005G023082F04LogY ^ 2) 3 3 = q11EdgeS005G023082F04LogH3 := by
  have hBridge1 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge8 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F04LogH3 = N3.frac (9087464584560618424809742612192302805411927147351) (62360176260586878600466253045257785311016929290157) := by simp only [q11EdgeS005G023082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F04LogH4 = N3.frac (10104064410059885790463700) (89092982766948846379345971) := by simp only [q11EdgeS005G023082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (89092982766948846379345971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8908596608655268371495179006465397901573847041451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22760455846791675738609 : Int) * (10104064410059885790463700 : Int) * (8908596608655268371495179006465397901573847041451 : Int) = (25552567986478579044937657960986414834011443700 : Int) * 899929118858069155346929 * 89092982766948846379345971 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH4) = N3.frac (25552567986478579044937657960986414834011443700) (8908596608655268371495179006465397901573847041451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8908596608655268371495179006465397901573847041451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (62360176260586878600466253045257785311016929290157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8908596608655268371495179006465397901573847041451 + (25552567986478579044937657960986414834011443700 : Int) * 7) * (62360176260586878600466253045257785311016929290157 : Int) = (9087464584560618424809742612192302805411927147351 : Int) * 7 * 8908596608655268371495179006465397901573847041451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH4)) = N3.frac (9087464584560618424809742612192302805411927147351) (62360176260586878600466253045257785311016929290157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62360176260586878600466253045257785311016929290157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62360176260586878600466253045257785311016929290157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9087464584560618424809742612192302805411927147351 : Int) * 62360176260586878600466253045257785311016929290157 = (9087464584560618424809742612192302805411927147351 : Int) * 62360176260586878600466253045257785311016929290157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH4)) = q11EdgeS005G023082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 3 2 q11EdgeS005G023082F04LogH4 q11EdgeS005G023082F04LogH3 q11EdgeS005G023082F04LogH4_exact hBridge32
theorem q11EdgeS005G023082F04LogH2_exact : hsum (q11EdgeS005G023082F04LogY ^ 2) 2 4 = q11EdgeS005G023082F04LogH2 := by
  have hBridge1 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge8 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F04LogH2 = N3.frac (57153912656204706663525072679505571762000735261149653206345675075553751648) (280598692370119157962490329032412291900592510804466509991957795345199389265) := by simp only [q11EdgeS005G023082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F04LogH3 = N3.frac (9087464584560618424809742612192302805411927147351) (62360176260586878600466253045257785311016929290157) := by simp only [q11EdgeS005G023082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62360176260586878600466253045257785311016929290157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56119738474023831592498065806482458380118502160893301998391559069039877853 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22760455846791675738609 : Int) * (9087464584560618424809742612192302805411927147351 : Int) * (56119738474023831592498065806482458380118502160893301998391559069039877853 : Int) = (206834836436175014205401374604622676376446620051270241590823201302774759 : Int) * 899929118858069155346929 * 62360176260586878600466253045257785311016929290157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH3) = N3.frac (206834836436175014205401374604622676376446620051270241590823201302774759) (56119738474023831592498065806482458380118502160893301998391559069039877853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56119738474023831592498065806482458380118502160893301998391559069039877853 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (280598692370119157962490329032412291900592510804466509991957795345199389265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56119738474023831592498065806482458380118502160893301998391559069039877853 + (206834836436175014205401374604622676376446620051270241590823201302774759 : Int) * 5) * (280598692370119157962490329032412291900592510804466509991957795345199389265 : Int) = (57153912656204706663525072679505571762000735261149653206345675075553751648 : Int) * 5 * 56119738474023831592498065806482458380118502160893301998391559069039877853 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH3)) = N3.frac (57153912656204706663525072679505571762000735261149653206345675075553751648) (280598692370119157962490329032412291900592510804466509991957795345199389265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (280598692370119157962490329032412291900592510804466509991957795345199389265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (280598692370119157962490329032412291900592510804466509991957795345199389265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57153912656204706663525072679505571762000735261149653206345675075553751648 : Int) * 280598692370119157962490329032412291900592510804466509991957795345199389265 = (57153912656204706663525072679505571762000735261149653206345675075553751648 : Int) * 280598692370119157962490329032412291900592510804466509991957795345199389265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH3)) = q11EdgeS005G023082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 2 3 q11EdgeS005G023082F04LogH3 q11EdgeS005G023082F04LogH2 q11EdgeS005G023082F04LogH3_exact hBridge32
theorem q11EdgeS005G023082F04LogH1_exact : hsum (q11EdgeS005G023082F04LogY ^ 2) 1 5 = q11EdgeS005G023082F04LogH1 := by
  have hBridge1 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge8 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F04LogH1 = N3.frac (256421481293816551843474634346138382557200972616687174799644517854035301395263713921720134046250081) (757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555) := by simp only [q11EdgeS005G023082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F04LogH2 = N3.frac (57153912656204706663525072679505571762000735261149653206345675075553751648) (280598692370119157962490329032412291900592510804466509991957795345199389265) := by simp only [q11EdgeS005G023082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (280598692370119157962490329032412291900592510804466509991957795345199389265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (252518933977367746333567515757127254943741552209309540559698373493710836007908217504449299993317185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22760455846791675738609 : Int) * (57153912656204706663525072679505571762000735261149653206345675075553751648 : Int) * (252518933977367746333567515757127254943741552209309540559698373493710836007908217504449299993317185 : Int) = (1300849105482935169969039529670375871153140135792544746648714786774821795785165472423611350977632 : Int) * 899929118858069155346929 * 280598692370119157962490329032412291900592510804466509991957795345199389265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH2) = N3.frac (1300849105482935169969039529670375871153140135792544746648714786774821795785165472423611350977632) (252518933977367746333567515757127254943741552209309540559698373493710836007908217504449299993317185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (252518933977367746333567515757127254943741552209309540559698373493710836007908217504449299993317185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 252518933977367746333567515757127254943741552209309540559698373493710836007908217504449299993317185 + (1300849105482935169969039529670375871153140135792544746648714786774821795785165472423611350977632 : Int) * 3) * (757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555 : Int) = (256421481293816551843474634346138382557200972616687174799644517854035301395263713921720134046250081 : Int) * 3 * 252518933977367746333567515757127254943741552209309540559698373493710836007908217504449299993317185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH2)) = N3.frac (256421481293816551843474634346138382557200972616687174799644517854035301395263713921720134046250081) (757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (256421481293816551843474634346138382557200972616687174799644517854035301395263713921720134046250081 : Int) * 757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555 = (256421481293816551843474634346138382557200972616687174799644517854035301395263713921720134046250081 : Int) * 757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH2)) = q11EdgeS005G023082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 1 4 q11EdgeS005G023082F04LogH2 q11EdgeS005G023082F04LogH1 q11EdgeS005G023082F04LogH2_exact hBridge32
theorem q11EdgeS005G023082F04LogH0_exact : hsum (q11EdgeS005G023082F04LogY ^ 2) 0 6 = q11EdgeS005G023082F04LogH0 := by
  have hBridge1 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge8 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F04LogH0 = N3.frac (229194565016950439388900644186589310690375409787614593966885771154705576262962912768888384402457346618702195459524346367308) (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865) := by simp only [q11EdgeS005G023082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F04LogH1 = N3.frac (256421481293816551843474634346138382557200972616687174799644517854035301395263713921720134046250081) (757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555) := by simp only [q11EdgeS005G023082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22760455846791675738609 : Int) * (256421481293816551843474634346138382557200972616687174799644517854035301395263713921720134046250081 : Int) * (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 : Int) = (1945423267718943082218623471293836686167321536789420069003253982553645071864977679708180646767396851201091682214133692443 : Int) * 899929118858069155346929 * 757556801932103239000702547271381764831224656627928621679095120481132508023724652513347899979951555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH1) = N3.frac (1945423267718943082218623471293836686167321536789420069003253982553645071864977679708180646767396851201091682214133692443) (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 + (1945423267718943082218623471293836686167321536789420069003253982553645071864977679708180646767396851201091682214133692443 : Int) * 1) * (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 : Int) = (229194565016950439388900644186589310690375409787614593966885771154705576262962912768888384402457346618702195459524346367308 : Int) * 1 * 227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH1)) = N3.frac (229194565016950439388900644186589310690375409787614593966885771154705576262962912768888384402457346618702195459524346367308) (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (229194565016950439388900644186589310690375409787614593966885771154705576262962912768888384402457346618702195459524346367308 : Int) * 227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 = (229194565016950439388900644186589310690375409787614593966885771154705576262962912768888384402457346618702195459524346367308 : Int) * 227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082F04LogY ^ 2) * q11EdgeS005G023082F04LogH1)) = q11EdgeS005G023082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 0 5 q11EdgeS005G023082F04LogH1 q11EdgeS005G023082F04LogH0 q11EdgeS005G023082F04LogH1_exact hBridge32
theorem q11EdgeS005G023082F04LogP0_exact : (q11EdgeS005G023082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082F04LogP0 := by
  have hBridge1 : q11EdgeS005G023082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082F04LogP1_exact : (q11EdgeS005G023082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082F04LogP1 := by
  have hBridge1 : q11EdgeS005G023082F04LogP1 = N3.frac (22760455846791675738609) (899929118858069155346929) := by simp only [q11EdgeS005G023082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge10 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (22760455846791675738609 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 1 * 899929118858069155346929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F04LogP0 * (q11EdgeS005G023082F04LogY ^ 2)) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22760455846791675738609 : Int) * 899929118858069155346929 = (22760455846791675738609 : Int) * 899929118858069155346929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F04LogP0 * (q11EdgeS005G023082F04LogY ^ 2)) = q11EdgeS005G023082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 0 q11EdgeS005G023082F04LogP0 q11EdgeS005G023082F04LogP1 q11EdgeS005G023082F04LogP0_exact hBridge19
theorem q11EdgeS005G023082F04LogP2_exact : (q11EdgeS005G023082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082F04LogP2 := by
  have hBridge1 : q11EdgeS005G023082F04LogP2 = N3.frac (518038350353753377102545914391530105693254881) (809872418968660761045016273315036172870349731041) := by simp only [q11EdgeS005G023082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F04LogP1 = N3.frac (22760455846791675738609) (899929118858069155346929) := by simp only [q11EdgeS005G023082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge10 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge9.trans hBridge8
  have hInt11 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (809872418968660761045016273315036172870349731041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22760455846791675738609 : Int) * (22760455846791675738609 : Int) * (809872418968660761045016273315036172870349731041 : Int) = (518038350353753377102545914391530105693254881 : Int) * 899929118858069155346929 * 899929118858069155346929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F04LogP1 * (q11EdgeS005G023082F04LogY ^ 2)) = N3.frac (518038350353753377102545914391530105693254881) (809872418968660761045016273315036172870349731041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (809872418968660761045016273315036172870349731041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (809872418968660761045016273315036172870349731041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (518038350353753377102545914391530105693254881 : Int) * 809872418968660761045016273315036172870349731041 = (518038350353753377102545914391530105693254881 : Int) * 809872418968660761045016273315036172870349731041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F04LogP1 * (q11EdgeS005G023082F04LogY ^ 2)) = q11EdgeS005G023082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 1 q11EdgeS005G023082F04LogP1 q11EdgeS005G023082F04LogP2 q11EdgeS005G023082F04LogP1_exact hBridge19
theorem q11EdgeS005G023082F04LogP3_exact : (q11EdgeS005G023082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082F04LogP3 := by
  have hBridge1 : q11EdgeS005G023082F04LogP3 = N3.frac (11790789000171400613559979319949203072121290818262851719904969400529) (728827772389919890811663192291979978962577950141471454524565702195323089) := by simp only [q11EdgeS005G023082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F04LogP2 = N3.frac (518038350353753377102545914391530105693254881) (809872418968660761045016273315036172870349731041) := by simp only [q11EdgeS005G023082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge10 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge9.trans hBridge8
  have hInt11 : (809872418968660761045016273315036172870349731041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (728827772389919890811663192291979978962577950141471454524565702195323089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (518038350353753377102545914391530105693254881 : Int) * (22760455846791675738609 : Int) * (728827772389919890811663192291979978962577950141471454524565702195323089 : Int) = (11790789000171400613559979319949203072121290818262851719904969400529 : Int) * 809872418968660761045016273315036172870349731041 * 899929118858069155346929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F04LogP2 * (q11EdgeS005G023082F04LogY ^ 2)) = N3.frac (11790789000171400613559979319949203072121290818262851719904969400529) (728827772389919890811663192291979978962577950141471454524565702195323089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (728827772389919890811663192291979978962577950141471454524565702195323089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (728827772389919890811663192291979978962577950141471454524565702195323089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11790789000171400613559979319949203072121290818262851719904969400529 : Int) * 728827772389919890811663192291979978962577950141471454524565702195323089 = (11790789000171400613559979319949203072121290818262851719904969400529 : Int) * 728827772389919890811663192291979978962577950141471454524565702195323089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F04LogP2 * (q11EdgeS005G023082F04LogY ^ 2)) = q11EdgeS005G023082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 2 q11EdgeS005G023082F04LogP2 q11EdgeS005G023082F04LogP3 q11EdgeS005G023082F04LogP2_exact hBridge19
theorem q11EdgeS005G023082F04LogP4_exact : (q11EdgeS005G023082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082F04LogP4 := by
  have hBridge1 : q11EdgeS005G023082F04LogP4 = N3.frac (268363732437238131687402784392715075894947744096079401797924948478383806179987340030324161) (655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681) := by simp only [q11EdgeS005G023082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F04LogP3 = N3.frac (11790789000171400613559979319949203072121290818262851719904969400529) (728827772389919890811663192291979978962577950141471454524565702195323089) := by simp only [q11EdgeS005G023082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge10 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge9.trans hBridge8
  have hInt11 : (728827772389919890811663192291979978962577950141471454524565702195323089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11790789000171400613559979319949203072121290818262851719904969400529 : Int) * (22760455846791675738609 : Int) * (655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681 : Int) = (268363732437238131687402784392715075894947744096079401797924948478383806179987340030324161 : Int) * 728827772389919890811663192291979978962577950141471454524565702195323089 * 899929118858069155346929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F04LogP3 * (q11EdgeS005G023082F04LogY ^ 2)) = N3.frac (268363732437238131687402784392715075894947744096079401797924948478383806179987340030324161) (655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (268363732437238131687402784392715075894947744096079401797924948478383806179987340030324161 : Int) * 655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681 = (268363732437238131687402784392715075894947744096079401797924948478383806179987340030324161 : Int) * 655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F04LogP3 * (q11EdgeS005G023082F04LogY ^ 2)) = q11EdgeS005G023082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 3 q11EdgeS005G023082F04LogP3 q11EdgeS005G023082F04LogP4 q11EdgeS005G023082F04LogP3_exact hBridge19
theorem q11EdgeS005G023082F04LogP5_exact : (q11EdgeS005G023082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082F04LogP5 := by
  have hBridge1 : q11EdgeS005G023082F04LogP5 = N3.frac (6108080883017973518551783098227493215800482949204144653330485783743562622151196552027307543720271318617373232049) (590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649) := by simp only [q11EdgeS005G023082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F04LogP4 = N3.frac (268363732437238131687402784392715075894947744096079401797924948478383806179987340030324161) (655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681) := by simp only [q11EdgeS005G023082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge10 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge9.trans hBridge8
  have hInt11 : (655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (268363732437238131687402784392715075894947744096079401797924948478383806179987340030324161 : Int) * (22760455846791675738609 : Int) * (590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649 : Int) = (6108080883017973518551783098227493215800482949204144653330485783743562622151196552027307543720271318617373232049 : Int) * 655893335006149990476798742226304558295432603141063741713502268814833340280281084427141038943681 * 899929118858069155346929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F04LogP4 * (q11EdgeS005G023082F04LogY ^ 2)) = N3.frac (6108080883017973518551783098227493215800482949204144653330485783743562622151196552027307543720271318617373232049) (590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6108080883017973518551783098227493215800482949204144653330485783743562622151196552027307543720271318617373232049 : Int) * 590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649 = (6108080883017973518551783098227493215800482949204144653330485783743562622151196552027307543720271318617373232049 : Int) * 590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F04LogP4 * (q11EdgeS005G023082F04LogY ^ 2)) = q11EdgeS005G023082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 4 q11EdgeS005G023082F04LogP4 q11EdgeS005G023082F04LogP5 q11EdgeS005G023082F04LogP4_exact hBridge19
theorem q11EdgeS005G023082F04LogP6_exact : (q11EdgeS005G023082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082F04LogP6 := by
  have hBridge1 : q11EdgeS005G023082F04LogP6 = N3.frac (139022705246562896937941888182097825649794654801166179190315600373775552232830249842425568449907302718543264572405863934595817625479841) (531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921) := by simp only [q11EdgeS005G023082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F04LogP5 = N3.frac (6108080883017973518551783098227493215800482949204144653330485783743562622151196552027307543720271318617373232049) (590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649) := by simp only [q11EdgeS005G023082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge10 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge9.trans hBridge8
  have hInt11 : (590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6108080883017973518551783098227493215800482949204144653330485783743562622151196552027307543720271318617373232049 : Int) * (22760455846791675738609 : Int) * (531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921 : Int) = (139022705246562896937941888182097825649794654801166179190315600373775552232830249842425568449907302718543264572405863934595817625479841 : Int) * 590257511036964925471901352507260971439501527924221230903590953693901119976877753478390139625168700694808061759247305649 * 899929118858069155346929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F04LogP5 * (q11EdgeS005G023082F04LogY ^ 2)) = N3.frac (139022705246562896937941888182097825649794654801166179190315600373775552232830249842425568449907302718543264572405863934595817625479841) (531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (139022705246562896937941888182097825649794654801166179190315600373775552232830249842425568449907302718543264572405863934595817625479841 : Int) * 531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921 = (139022705246562896937941888182097825649794654801166179190315600373775552232830249842425568449907302718543264572405863934595817625479841 : Int) * 531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F04LogP5 * (q11EdgeS005G023082F04LogY ^ 2)) = q11EdgeS005G023082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04LogY ^ 2) 5 q11EdgeS005G023082F04LogP5 q11EdgeS005G023082F04LogP6 q11EdgeS005G023082F04LogP5_exact hBridge19
def q11EdgeS005G023082F04LogPositive : QI := ⟨((1728953284001 : Rat) / 549755813888), ((3457906568193 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082F04LogPositive_exact : logPos q11EdgeS005G023082F04LogArgument q11EdgeS005G023082F04LogK = q11EdgeS005G023082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082F04LogArgument q11EdgeS005G023082F04LogK q11EdgeS005G023082F04LogDown q11EdgeS005G023082F04LogUp q11EdgeS005G023082F04LogY q11EdgeS005G023082F04LogH0 q11EdgeS005G023082F04LogP6 q11EdgeS005G023082F04LogPositive
    q11EdgeS005G023082F04LogDown_exact q11EdgeS005G023082F04LogUp_exact q11EdgeS005G023082F04LogY_exact q11EdgeS005G023082F04LogH0_exact q11EdgeS005G023082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F04LogDown = N3.frac (398890125785) (549755813888) := by simp only [q11EdgeS005G023082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082F04LogUp = N3.frac (797780251571) (1099511627776) := by simp only [q11EdgeS005G023082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082F04LogY = N3.frac (-150865688103) (948645939673) := by simp only [q11EdgeS005G023082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082F04LogH0 = N3.frac (229194565016950439388900644186589310690375409787614593966885771154705576262962912768888384402457346618702195459524346367308) (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865) := by simp only [q11EdgeS005G023082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082F04LogP6 = N3.frac (139022705246562896937941888182097825649794654801166179190315600373775552232830249842425568449907302718543264572405863934595817625479841) (531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921) := by simp only [q11EdgeS005G023082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (398890125785 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (948645939673 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-150865688103 : Int) * 1 < (0 : Int) * 948645939673 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082F04LogY) = N3.frac (150865688103) (948645939673) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-150865688103) (948645939673))
  have hInt18 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-150865688103 : Int) * (229194565016950439388900644186589310690375409787614593966885771154705576262962912768888384402457346618702195459524346367308 : Int) * (215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145 : Int) = (-34577595760749999897054690505909763081967940176999076805779174261254445629283043108447511123280700081738087086837942799785229803736724 : Int) * 948645939673 * 227249141749231496306682020715295474004208088250825173897882517172151931191097935089180203755689949767501103777310212674865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogH0) = N3.frac (-34577595760749999897054690505909763081967940176999076805779174261254445629283043108447511123280700081738087086837942799785229803736724) (215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-34577595760749999897054690505909763081967940176999076805779174261254445629283043108447511123280700081738087086837942799785229803736724 : Int) * (215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145 : Int) = (-69155191521499999794109381011819526163935880353998153611558348522508891258566086216895022246561400163476174173675885599570459607473448 : Int) * 1 * 215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogH0)) = N3.frac (-69155191521499999794109381011819526163935880353998153611558348522508891258566086216895022246561400163476174173675885599570459607473448) (215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (503911162517289339339686301358772976711628459452421830531424834395059191687188218046853068510497001196856336190330006749694925492015918779823708272294611833 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (150865688103 : Int) * (139022705246562896937941888182097825649794654801166179190315600373775552232830249842425568449907302718543264572405863934595817625479841 : Int) * (503911162517289339339686301358772976711628459452421830531424834395059191687188218046853068510497001196856336190330006749694925492015918779823708272294611833 : Int) = (20973756088963259722211674649219272232716393697229288270398362444125212683684753709670940706756192311197752147491992728684989013253911758020031623 : Int) * 948645939673 * 531189921806852874709533033355722029041677617836060534411623191206257600397925545727813605530733679422489542685950974720875202634338065096501921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) = N3.frac (20973756088963259722211674649219272232716393697229288270398362444125212683684753709670940706756192311197752147491992728684989013253911758020031623) (503911162517289339339686301358772976711628459452421830531424834395059191687188218046853068510497001196856336190330006749694925492015918779823708272294611833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (948645939673 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-150865688103 : Int) * (-150865688103 : Int) * (899929118858069155346929 : Int) = (22760455846791675738609 : Int) * 948645939673 * 948645939673 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) = N3.frac (22760455846791675738609) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082F04LogY ^ 2) = (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogY) := pow_two q11EdgeS005G023082F04LogY
  have hBridge39 : (q11EdgeS005G023082F04LogY ^ 2) = N3.frac (22760455846791675738609) (899929118858069155346929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 899929118858069155346929 - (22760455846791675738609 : Int) * 1) * (899929118858069155346929 : Int) = (877168663011277479608320 : Int) * 1 * 899929118858069155346929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2)) = N3.frac (877168663011277479608320) (899929118858069155346929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (503911162517289339339686301358772976711628459452421830531424834395059191687188218046853068510497001196856336190330006749694925492015918779823708272294611833 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (899929118858069155346929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (491166550164114575519771843436245159120763521014046165311213611422340973385457478106452274572521742308559376183016954885141550546476363332072682780507504640 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (877168663011277479608320 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (20973756088963259722211674649219272232716393697229288270398362444125212683684753709670940706756192311197752147491992728684989013253911758020031623 : Int) * 899929118858069155346929 * (491166550164114575519771843436245159120763521014046165311213611422340973385457478106452274572521742308559376183016954885141550546476363332072682780507504640 : Int) = (20973756088963259722211674649219272232716393697229288270398362444125212683684753709670940706756192311197752147491992728684989013253911758020031623 : Int) * 503911162517289339339686301358772976711628459452421830531424834395059191687188218046853068510497001196856336190330006749694925492015918779823708272294611833 * (877168663011277479608320 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) / ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2))) = N3.frac (20973756088963259722211674649219272232716393697229288270398362444125212683684753709670940706756192311197752147491992728684989013253911758020031623) (491166550164114575519771843436245159120763521014046165311213611422340973385457478106452274572521742308559376183016954885141550546476363332072682780507504640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (491166550164114575519771843436245159120763521014046165311213611422340973385457478106452274572521742308559376183016954885141550546476363332072682780507504640 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (245583275082057287759885921718122579560381760507023082655606805711170486692728739053226137286260871154279688091508477442570775273238181666036341390253752320 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (20973756088963259722211674649219272232716393697229288270398362444125212683684753709670940706756192311197752147491992728684989013253911758020031623 : Int) * (245583275082057287759885921718122579560381760507023082655606805711170486692728739053226137286260871154279688091508477442570775273238181666036341390253752320 : Int) = (20973756088963259722211674649219272232716393697229288270398362444125212683684753709670940706756192311197752147491992728684989013253911758020031623 : Int) * 1 * 491166550164114575519771843436245159120763521014046165311213611422340973385457478106452274572521742308559376183016954885141550546476363332072682780507504640 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) / ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2)))) = N3.frac (20973756088963259722211674649219272232716393697229288270398362444125212683684753709670940706756192311197752147491992728684989013253911758020031623) (245583275082057287759885921718122579560381760507023082655606805711170486692728739053226137286260871154279688091508477442570775273238181666036341390253752320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G023082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G023082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G023082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((797780251571 : Int) * 549755813888 - (398890125785 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082F04LogUp - q11EdgeS005G023082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (797780251570 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (398890125785 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (797780251570 : Int) = (1 : Int) * 1099511627776 * (398890125785 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082F04LogUp - q11EdgeS005G023082F04LogDown) / q11EdgeS005G023082F04LogDown) = N3.frac (1) (797780251570) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (245583275082057287759885921718122579560381760507023082655606805711170486692728739053226137286260871154279688091508477442570775273238181666036341390253752320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-69155191521499999794109381011819526163935880353998153611558348522508891258566086216895022246561400163476174173675885599570459607473448 : Int) * 245583275082057287759885921718122579560381760507023082655606805711170486692728739053226137286260871154279688091508477442570775273238181666036341390253752320 - (20973756088963259722211674649219272232716393697229288270398362444125212683684753709670940706756192311197752147491992728684989013253911758020031623 : Int) * 215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145) * (18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640 : Int) = (-6066076690335277902459409140653526318522840672224994185887001136852116887058566453214816636965228869905835415748310558897480625525650372553986809497126423707 : Int) * 215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145 * 245583275082057287759885921718122579560381760507023082655606805711170486692728739053226137286260871154279688091508477442570775273238181666036341390253752320 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) / ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2))))) = N3.frac (-6066076690335277902459409140653526318522840672224994185887001136852116887058566453214816636965228869905835415748310558897480625525650372553986809497126423707) (18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-6066076690335277902459409140653526318522840672224994185887001136852116887058566453214816636965228869905835415748310558897480625525650372553986809497126423707 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640) * (360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000 : Int) = (1134313294892307894023341034319713506520160821653899782332949898281330643829908113616236294534517531282453993484493822812400446128800167395472806623686378088476457081271313 : Int) * 18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) / ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2))))) + ((q11EdgeS005G023082F04LogK : Rat) * L2.lo)) = N3.frac (1134313294892307894023341034319713506520160821653899782332949898281330643829908113616236294534517531282453993484493822812400446128800167395472806623686378088476457081271313) (360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (245583275082057287759885921718122579560381760507023082655606805711170486692728739053226137286260871154279688091508477442570775273238181666036341390253752320 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3781982436263682231502243194459087725229879111808155472896344807952025495068022581419682514208417415775907196609230552615589939207867997656959657409907785728 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-69155191521499999794109381011819526163935880353998153611558348522508891258566086216895022246561400163476174173675885599570459607473448 : Int) * 245583275082057287759885921718122579560381760507023082655606805711170486692728739053226137286260871154279688091508477442570775273238181666036341390253752320 + (20973756088963259722211674649219272232716393697229288270398362444125212683684753709670940706756192311197752147491992728684989013253911758020031623 : Int) * 215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145) * (3781982436263682231502243194459087725229879111808155472896344807952025495068022581419682514208417415775907196609230552615589939207867997656959657409907785728 : Int) = (-1213215337421063892951813428686585684508614549677333911302738148642153814132656739985472913135180800213076359964771345636742749061632412902576879752408310753 : Int) * 215578975614582487739460194530275926540565925834930958010000392647734627472300738765245313447046096117633252469891136439366782753419145 * 245583275082057287759885921718122579560381760507023082655606805711170486692728739053226137286260871154279688091508477442570775273238181666036341390253752320 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) / ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2))))) = N3.frac (-1213215337421063892951813428686585684508614549677333911302738148642153814132656739985472913135180800213076359964771345636742749061632412902576879752408310753) (3781982436263682231502243194459087725229879111808155472896344807952025495068022581419682514208417415775907196609230552615589939207867997656959657409907785728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3781982436263682231502243194459087725229879111808155472896344807952025495068022581419682514208417415775907196609230552615589939207867997656959657409907785728 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (797780251570 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1213215337421063892951813428686585684508614549677333911302738148642153814132656739985472913135180800213076359964771345636742749061632412902576879752408310753 : Int) * 797780251570 + (1 : Int) * 3781982436263682231502243194459087725229879111808155472896344807952025495068022581419682514208417415775907196609230552615589939207867997656959657409907785728) * (18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640 : Int) = (-6066076687081616305719839923323224678435518618816165132352590200258554006922632715646269530312745779172970100351736219043738227722565796509692794027186336613 : Int) * 3781982436263682231502243194459087725229879111808155472896344807952025495068022581419682514208417415775907196609230552615589939207867997656959657409907785728 * 797780251570 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) / ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2))))) + ((q11EdgeS005G023082F04LogUp - q11EdgeS005G023082F04LogDown) / q11EdgeS005G023082F04LogDown)) = N3.frac (-6066076687081616305719839923323224678435518618816165132352590200258554006922632715646269530312745779172970100351736219043738227722565796509692794027186336613) (18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6066076687081616305719839923323224678435518618816165132352590200258554006922632715646269530312745779172970100351736219043738227722565796509692794027186336613 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640) * (360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000 : Int) = (1134313294954366564006901954619947227220899311439481490223749571636218925975567414568524879129800727832219721066505708936975871805495329975193947751275351840220231331974127 : Int) * 18909912181318411157511215972295438626149395559040777364481724039760127475340112907098412571042087078879535983046152763077949696039339988284798287049538928640 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) / ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2))))) + ((q11EdgeS005G023082F04LogUp - q11EdgeS005G023082F04LogDown) / q11EdgeS005G023082F04LogDown)) + ((q11EdgeS005G023082F04LogK : Rat) * L2.hi)) = N3.frac (1134313294954366564006901954619947227220899311439481490223749571636218925975567414568524879129800727832219721066505708936975871805495329975193947751275351840220231331974127) (360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3457906568002 : Int) * 360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000 ≤ (1134313294892307894023341034319713506520160821653899782332949898281330643829908113616236294534517531282453993484493822812400446128800167395472806623686378088476457081271313 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1134313294892307894023341034319713506520160821653899782332949898281330643829908113616236294534517531282453993484493822812400446128800167395472806623686378088476457081271313 : Int) * 1099511627776 < ((3457906568002 : Int)+1) * 360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) / ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2))))) + ((q11EdgeS005G023082F04LogK : Rat) * L2.lo))) = N3.frac (3457906568002) 1099511627776 := root129_rdn_cert (3457906568002 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3457906568193 : Int)-1) * 360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000 < (1134313294954366564006901954619947227220899311439481490223749571636218925975567414568524879129800727832219721066505708936975871805495329975193947751275351840220231331974127 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1134313294954366564006901954619947227220899311439481490223749571636218925975567414568524879129800727832219721066505708936975871805495329975193947751275351840220231331974127 : Int) * 1099511627776 ≤ (3457906568193 : Int) * 360677951456421111250137633748921177409160529309096858300814133448793935305406816617935420437661878182974548016474776517447465821062850728698697796812800000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) / ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2))))) + ((q11EdgeS005G023082F04LogUp - q11EdgeS005G023082F04LogDown) / q11EdgeS005G023082F04LogDown)) + ((q11EdgeS005G023082F04LogK : Rat) * L2.hi))) = N3.frac (3457906568193) 1099511627776 := root129_rup_cert (3457906568193 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082F04LogPositive.lo = N3.frac (1728953284001) (549755813888) := by simp only [q11EdgeS005G023082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082F04LogPositive.hi = N3.frac (3457906568193) (1099511627776) := by simp only [q11EdgeS005G023082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3457906568002 : Int) * 549755813888 = (1728953284001 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) / ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2))))) + ((q11EdgeS005G023082F04LogK : Rat) * L2.lo))) = q11EdgeS005G023082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3457906568193 : Int) * 1099511627776 = (3457906568193 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082F04LogY * q11EdgeS005G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F04LogY) * q11EdgeS005G023082F04LogP6) / ((1 : Rat) - (q11EdgeS005G023082F04LogY ^ 2))))) + ((q11EdgeS005G023082F04LogUp - q11EdgeS005G023082F04LogDown) / q11EdgeS005G023082F04LogDown)) + ((q11EdgeS005G023082F04LogK : Rat) * L2.hi))) = q11EdgeS005G023082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082F04LogValue : QI := ⟨((1728953284001 : Rat) / 549755813888), ((3457906568193 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082F04LogValue_exact : logI q11EdgeS005G023082F04LogArgument = q11EdgeS005G023082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082F04LogArgument q11EdgeS005G023082F04LogK q11EdgeS005G023082F04LogPositive q11EdgeS005G023082F04LogValue q11EdgeS005G023082F04LogK_exact q11EdgeS005G023082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F04LogArgument = N3.frac (24089270641297187269480145515613698876212506281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (24089270641297187269480145515613698876212506281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082F04LogPositive.lo = N3.frac (1728953284001) (549755813888) := by simp only [q11EdgeS005G023082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082F04LogPositive.hi = N3.frac (3457906568193) (1099511627776) := by simp only [q11EdgeS005G023082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082F04LogValue.lo = N3.frac (1728953284001) (549755813888) := by simp only [q11EdgeS005G023082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082F04LogValue.hi = N3.frac (3457906568193) (1099511627776) := by simp only [q11EdgeS005G023082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1728953284001 : Int) * 549755813888 = (1728953284001 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082F04LogPositive.lo = q11EdgeS005G023082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3457906568193 : Int) * 1099511627776 = (3457906568193 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082F04LogPositive.hi = q11EdgeS005G023082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082F04AtanMagnitude : Rat := ((152891472328433299395341 : Rat) / 26710827964350000000000)
def q11EdgeS005G023082F04AtanReduced : Rat := ((26710827964350000000000 : Rat) / 152891472328433299395341)
def q11EdgeS005G023082F04AtanRatio : Rat := ((-46048160471033299395341 : Rat) / 638276717278083197581364)
def q11EdgeS005G023082F04AtanDown : Rat := ((-79323726693 : Rat) / 1099511627776)
def q11EdgeS005G023082F04AtanUp : Rat := ((-19830931673 : Rat) / 274877906944)
def q11EdgeS005G023082F04AtanIndex : Nat := 1
theorem q11EdgeS005G023082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082F04AtanArgument = q11EdgeS005G023082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082F04AtanArgument = N3.frac (152891472328433299395341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 26710827964350000000000 ≤ (152891472328433299395341 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G023082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082F04AtanMagnitude = N3.frac (152891472328433299395341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (152891472328433299395341 : Int) * 26710827964350000000000 = (152891472328433299395341 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082F04AtanArgument = q11EdgeS005G023082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082F04AtanMagnitude = q11EdgeS005G023082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G023082F04AtanMagnitude = N3.frac (152891472328433299395341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 26710827964350000000000 < (152891472328433299395341 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (152891472328433299395341 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (152891472328433299395341 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 26710827964350000000000 * (152891472328433299395341 : Int) = (26710827964350000000000 : Int) * 1 * (152891472328433299395341 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G023082F04AtanMagnitude) = N3.frac (26710827964350000000000) (152891472328433299395341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G023082F04AtanReduced = N3.frac (26710827964350000000000) (152891472328433299395341) := by simp only [q11EdgeS005G023082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (152891472328433299395341 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (152891472328433299395341 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (26710827964350000000000 : Int) * 152891472328433299395341 = (26710827964350000000000 : Int) * 152891472328433299395341 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G023082F04AtanMagnitude) = q11EdgeS005G023082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G023082F04AtanIndex_exact : atIdx q11EdgeS005G023082F04AtanReduced = q11EdgeS005G023082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G023082F04AtanReduced = N3.frac (26710827964350000000000) (152891472328433299395341) := by simp only [q11EdgeS005G023082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (152891472328433299395341 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 152891472328433299395341 ≤ (26710827964350000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (152891472328433299395341 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (26710827964350000000000 : Int) * 8 < (3 : Int) * 152891472328433299395341 := by decide +kernel
  have hBridge25 : q11EdgeS005G023082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G023082F04AtanIndex]
theorem q11EdgeS005G023082F04AtanRatio_exact : (q11EdgeS005G023082F04AtanReduced - (q11EdgeS005G023082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082F04AtanReduced * ((q11EdgeS005G023082F04AtanIndex : Rat) / 4)) = q11EdgeS005G023082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G023082F04AtanReduced = N3.frac (26710827964350000000000) (152891472328433299395341) := by simp only [q11EdgeS005G023082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G023082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G023082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G023082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (152891472328433299395341 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (611565889313733197581364 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((26710827964350000000000 : Int) * 4 - (1 : Int) * 152891472328433299395341) * (611565889313733197581364 : Int) = (-46048160471033299395341 : Int) * 152891472328433299395341 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082F04AtanReduced - ((q11EdgeS005G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-46048160471033299395341) (611565889313733197581364) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (152891472328433299395341 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (152891472328433299395341 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26710827964350000000000 : Int) * (1 : Int) * (152891472328433299395341 : Int) = (6677706991087500000000 : Int) * 152891472328433299395341 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F04AtanReduced * ((q11EdgeS005G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (6677706991087500000000) (152891472328433299395341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152891472328433299395341 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (152891472328433299395341 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 152891472328433299395341 + (6677706991087500000000 : Int) * 1) * (152891472328433299395341 : Int) = (159569179319520799395341 : Int) * 1 * 152891472328433299395341 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082F04AtanReduced * ((q11EdgeS005G023082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (159569179319520799395341) (152891472328433299395341) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (611565889313733197581364 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (152891472328433299395341 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (638276717278083197581364 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (159569179319520799395341 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-46048160471033299395341 : Int) * 152891472328433299395341 * (638276717278083197581364 : Int) = (-46048160471033299395341 : Int) * 611565889313733197581364 * (159569179319520799395341 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082F04AtanReduced - ((q11EdgeS005G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082F04AtanReduced * ((q11EdgeS005G023082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-46048160471033299395341) (638276717278083197581364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082F04AtanRatio = N3.frac (-46048160471033299395341) (638276717278083197581364) := by simp only [q11EdgeS005G023082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (638276717278083197581364 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (638276717278083197581364 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-46048160471033299395341 : Int) * 638276717278083197581364 = (-46048160471033299395341 : Int) * 638276717278083197581364 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082F04AtanReduced - ((q11EdgeS005G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082F04AtanReduced * ((q11EdgeS005G023082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082F04AtanDown_exact : rdn q11EdgeS005G023082F04AtanRatio = q11EdgeS005G023082F04AtanDown := by
  have hBridge1 : q11EdgeS005G023082F04AtanRatio = N3.frac (-46048160471033299395341) (638276717278083197581364) := by simp only [q11EdgeS005G023082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (638276717278083197581364 : Nat) := by decide +kernel
  have hInt3 : (-79323726693 : Int) * 638276717278083197581364 ≤ (-46048160471033299395341 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-46048160471033299395341 : Int) * 1099511627776 < ((-79323726693 : Int)+1) * 638276717278083197581364 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082F04AtanRatio) = N3.frac (-79323726693) 1099511627776 := root129_rdn_cert (-79323726693 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-79323726693 : Int) * 1099511627776 = (-79323726693 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082F04AtanRatio) = q11EdgeS005G023082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082F04AtanUp_exact : rup q11EdgeS005G023082F04AtanRatio = q11EdgeS005G023082F04AtanUp := by
  have hBridge1 : q11EdgeS005G023082F04AtanRatio = N3.frac (-46048160471033299395341) (638276717278083197581364) := by simp only [q11EdgeS005G023082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (638276717278083197581364 : Nat) := by decide +kernel
  have hInt3 : ((-79323726692 : Int)-1) * 638276717278083197581364 < (-46048160471033299395341 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-46048160471033299395341 : Int) * 1099511627776 ≤ (-79323726692 : Int) * 638276717278083197581364 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082F04AtanRatio) = N3.frac (-79323726692) 1099511627776 := root129_rup_cert (-79323726692 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082F04AtanUp = N3.frac (-19830931673) (274877906944) := by simp only [q11EdgeS005G023082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-79323726692 : Int) * 274877906944 = (-19830931673 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082F04AtanRatio) = q11EdgeS005G023082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082F04AtanH0 : Rat := ((992446747469702756235187988502412882002399563582806917248676420812140707096428460817846119416972122627168543283740357530037 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G023082F04AtanH1 : Rat := ((819796387064339110803770426653807171589928237363334490463017219313694901208990062154587234974507081 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G023082F04AtanH2 : Rat := ((135543475155747676403399837027913464989957645904996411614609048227928676357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G023082F04AtanH3 : Rat := ((16011714177244594941839737119216109373889366744471 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G023082F04AtanH4 : Rat := ((13241553733212729075321695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G023082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082F04AtanP1 : Rat := ((6292253616465760716249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G023082F04AtanP2 : Rat := ((39592455573926444558233973457568781492630001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G023082F04AtanP3 : Rat := ((249125771769798636555739935249120231783837491820523140580505586249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G023082F04AtanP4 : Rat := ((1567562538373339188355310710435587705914412709666814199461509151098125325881879885260001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G023082F04AtanP5 : Rat := ((9863501051115891316561075918276045514420528327603325438908430476501465504923367913568817305342900003350456249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G023082F04AtanP6 : Rat := ((62063650159897799285984932531930494189543465862088286038649877732631182224113070494323040429668395739896655688127339386295177890001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G023082F04AtanH6_exact : hsum (-q11EdgeS005G023082F04AtanDown ^ 2) 6 0 = q11EdgeS005G023082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge8 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (-6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082F04AtanH5_exact : hsum (-q11EdgeS005G023082F04AtanDown ^ 2) 5 1 = q11EdgeS005G023082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge8 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (-6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6292253616465760716249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH6)) = q11EdgeS005G023082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F04AtanDown ^ 2) 5 0 q11EdgeS005G023082F04AtanH6 q11EdgeS005G023082F04AtanH5 q11EdgeS005G023082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_53a7ac9da71b2814 : q11EdgeS005G023082F04AtanH4 = N3.frac (13241553733212729075321695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanH4_exact : hsum (-q11EdgeS005G023082F04AtanDown ^ 2) 4 2 = q11EdgeS005G023082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge8 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (-6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F04AtanH4 = N3.frac (13241553733212729075321695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_53a7ac9da71b2814
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6292253616465760716249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6292253616465760716249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH5) = N3.frac (-6292253616465760716249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6292253616465760716249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13241553733212729075321695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH5)) = N3.frac (13241553733212729075321695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13241553733212729075321695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13241553733212729075321695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH5)) = q11EdgeS005G023082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F04AtanDown ^ 2) 4 1 q11EdgeS005G023082F04AtanH5 q11EdgeS005G023082F04AtanH4 q11EdgeS005G023082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ca8cb0bc495e1539 : q11EdgeS005G023082F04AtanH3 = N3.frac (16011714177244594941839737119216109373889366744471) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanH3_exact : hsum (-q11EdgeS005G023082F04AtanDown ^ 2) 3 3 = q11EdgeS005G023082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge8 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (-6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F04AtanH3 = N3.frac (16011714177244594941839737119216109373889366744471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca8cb0bc495e1539
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F04AtanH4 = N3.frac (13241553733212729075321695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_53a7ac9da71b2814
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6292253616465760716249 : Int) * (13241553733212729075321695 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9257690485048165485828005809000548903698746895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH4) = N3.frac (-9257690485048165485828005809000548903698746895) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9257690485048165485828005809000548903698746895 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16011714177244594941839737119216109373889366744471 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH4)) = N3.frac (16011714177244594941839737119216109373889366744471) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16011714177244594941839737119216109373889366744471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16011714177244594941839737119216109373889366744471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH4)) = q11EdgeS005G023082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F04AtanDown ^ 2) 3 2 q11EdgeS005G023082F04AtanH4 q11EdgeS005G023082F04AtanH3 q11EdgeS005G023082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ccc7f4a678317d9d : q11EdgeS005G023082F04AtanH2 = N3.frac (135543475155747676403399837027913464989957645904996411614609048227928676357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanH2_exact : hsum (-q11EdgeS005G023082F04AtanDown ^ 2) 2 4 = q11EdgeS005G023082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge8 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (-6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F04AtanH2 = N3.frac (135543475155747676403399837027913464989957645904996411614609048227928676357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ccc7f4a678317d9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F04AtanH3 = N3.frac (16011714177244594941839737119216109373889366744471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca8cb0bc495e1539
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6292253616465760716249 : Int) * (16011714177244594941839737119216109373889366744471 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-100749766437583394902814105858252145751722830885249632150925854320609279 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH3) = N3.frac (-100749766437583394902814105858252145751722830885249632150925854320609279) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-100749766437583394902814105858252145751722830885249632150925854320609279 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135543475155747676403399837027913464989957645904996411614609048227928676357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH3)) = N3.frac (135543475155747676403399837027913464989957645904996411614609048227928676357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135543475155747676403399837027913464989957645904996411614609048227928676357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135543475155747676403399837027913464989957645904996411614609048227928676357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH3)) = q11EdgeS005G023082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F04AtanDown ^ 2) 2 3 q11EdgeS005G023082F04AtanH3 q11EdgeS005G023082F04AtanH2 q11EdgeS005G023082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8e828115dba7ea0e : q11EdgeS005G023082F04AtanH1 = N3.frac (819796387064339110803770426653807171589928237363334490463017219313694901208990062154587234974507081) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanH1_exact : hsum (-q11EdgeS005G023082F04AtanDown ^ 2) 1 5 = q11EdgeS005G023082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge8 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (-6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F04AtanH1 = N3.frac (819796387064339110803770426653807171589928237363334490463017219313694901208990062154587234974507081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e828115dba7ea0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F04AtanH2 = N3.frac (135543475155747676403399837027913464989957645904996411614609048227928676357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ccc7f4a678317d9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6292253616465760716249 : Int) * (135543475155747676403399837027913464989957645904996411614609048227928676357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-852873921737090306104310073823464177371001247992275322197933232619897738852183201417722832024893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH2) = N3.frac (-852873921737090306104310073823464177371001247992275322197933232619897738852183201417722832024893) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-852873921737090306104310073823464177371001247992275322197933232619897738852183201417722832024893 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819796387064339110803770426653807171589928237363334490463017219313694901208990062154587234974507081 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH2)) = N3.frac (819796387064339110803770426653807171589928237363334490463017219313694901208990062154587234974507081) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819796387064339110803770426653807171589928237363334490463017219313694901208990062154587234974507081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819796387064339110803770426653807171589928237363334490463017219313694901208990062154587234974507081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH2)) = q11EdgeS005G023082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F04AtanDown ^ 2) 1 4 q11EdgeS005G023082F04AtanH2 q11EdgeS005G023082F04AtanH1 q11EdgeS005G023082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21e1abf4263d5eaa : q11EdgeS005G023082F04AtanH0 = N3.frac (992446747469702756235187988502412882002399563582806917248676420812140707096428460817846119416972122627168543283740357530037) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanH0_exact : hsum (-q11EdgeS005G023082F04AtanDown ^ 2) 0 6 = q11EdgeS005G023082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge8 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (-6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F04AtanH0 = N3.frac (992446747469702756235187988502412882002399563582806917248676420812140707096428460817846119416972122627168543283740357530037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21e1abf4263d5eaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F04AtanH1 = N3.frac (819796387064339110803770426653807171589928237363334490463017219313694901208990062154587234974507081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e828115dba7ea0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6292253616465760716249 : Int) * (819796387064339110803770426653807171589928237363334490463017219313694901208990062154587234974507081 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1719455593757050782340892718746689614537166656444135191127431456008627380055399114567341595880942475654177925767427419723 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH1) = N3.frac (-1719455593757050782340892718746689614537166656444135191127431456008627380055399114567341595880942475654177925767427419723) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1719455593757050782340892718746689614537166656444135191127431456008627380055399114567341595880942475654177925767427419723 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992446747469702756235187988502412882002399563582806917248676420812140707096428460817846119416972122627168543283740357530037 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH1)) = N3.frac (992446747469702756235187988502412882002399563582806917248676420812140707096428460817846119416972122627168543283740357530037) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992446747469702756235187988502412882002399563582806917248676420812140707096428460817846119416972122627168543283740357530037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992446747469702756235187988502412882002399563582806917248676420812140707096428460817846119416972122627168543283740357530037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082F04AtanDown ^ 2)) * q11EdgeS005G023082F04AtanH1)) = q11EdgeS005G023082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F04AtanDown ^ 2) 0 5 q11EdgeS005G023082F04AtanH1 q11EdgeS005G023082F04AtanH0 q11EdgeS005G023082F04AtanH1_exact hBridge33
theorem q11EdgeS005G023082F04AtanP0_exact : (q11EdgeS005G023082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G023082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b1997823c4e33727 : q11EdgeS005G023082F04AtanP1 = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanP1_exact : (q11EdgeS005G023082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G023082F04AtanP1 = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1997823c4e33727
  have hBridge2 : q11EdgeS005G023082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge10 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6292253616465760716249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F04AtanP0 * (q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6292253616465760716249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6292253616465760716249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F04AtanP0 * (q11EdgeS005G023082F04AtanDown ^ 2)) = q11EdgeS005G023082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04AtanDown ^ 2) 0 q11EdgeS005G023082F04AtanP0 q11EdgeS005G023082F04AtanP1 q11EdgeS005G023082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fcf89e4689eef71c : q11EdgeS005G023082F04AtanP2 = N3.frac (39592455573926444558233973457568781492630001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanP2_exact : (q11EdgeS005G023082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G023082F04AtanP2 = N3.frac (39592455573926444558233973457568781492630001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fcf89e4689eef71c
  have hBridge2 : q11EdgeS005G023082F04AtanP1 = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1997823c4e33727
  have hBridge3 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge10 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6292253616465760716249 : Int) * (6292253616465760716249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (39592455573926444558233973457568781492630001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F04AtanP1 * (q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (39592455573926444558233973457568781492630001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39592455573926444558233973457568781492630001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (39592455573926444558233973457568781492630001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F04AtanP1 * (q11EdgeS005G023082F04AtanDown ^ 2)) = q11EdgeS005G023082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04AtanDown ^ 2) 1 q11EdgeS005G023082F04AtanP1 q11EdgeS005G023082F04AtanP2 q11EdgeS005G023082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1a70b5f3cef4cb42 : q11EdgeS005G023082F04AtanP3 = N3.frac (249125771769798636555739935249120231783837491820523140580505586249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanP3_exact : (q11EdgeS005G023082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G023082F04AtanP3 = N3.frac (249125771769798636555739935249120231783837491820523140580505586249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a70b5f3cef4cb42
  have hBridge2 : q11EdgeS005G023082F04AtanP2 = N3.frac (39592455573926444558233973457568781492630001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fcf89e4689eef71c
  have hBridge3 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge10 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39592455573926444558233973457568781492630001 : Int) * (6292253616465760716249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (249125771769798636555739935249120231783837491820523140580505586249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F04AtanP2 * (q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (249125771769798636555739935249120231783837491820523140580505586249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249125771769798636555739935249120231783837491820523140580505586249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (249125771769798636555739935249120231783837491820523140580505586249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F04AtanP2 * (q11EdgeS005G023082F04AtanDown ^ 2)) = q11EdgeS005G023082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04AtanDown ^ 2) 2 q11EdgeS005G023082F04AtanP2 q11EdgeS005G023082F04AtanP3 q11EdgeS005G023082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1dcb8b14cf495d2e : q11EdgeS005G023082F04AtanP4 = N3.frac (1567562538373339188355310710435587705914412709666814199461509151098125325881879885260001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanP4_exact : (q11EdgeS005G023082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G023082F04AtanP4 = N3.frac (1567562538373339188355310710435587705914412709666814199461509151098125325881879885260001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1dcb8b14cf495d2e
  have hBridge2 : q11EdgeS005G023082F04AtanP3 = N3.frac (249125771769798636555739935249120231783837491820523140580505586249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a70b5f3cef4cb42
  have hBridge3 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge10 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249125771769798636555739935249120231783837491820523140580505586249 : Int) * (6292253616465760716249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1567562538373339188355310710435587705914412709666814199461509151098125325881879885260001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F04AtanP3 * (q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (1567562538373339188355310710435587705914412709666814199461509151098125325881879885260001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1567562538373339188355310710435587705914412709666814199461509151098125325881879885260001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1567562538373339188355310710435587705914412709666814199461509151098125325881879885260001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F04AtanP3 * (q11EdgeS005G023082F04AtanDown ^ 2)) = q11EdgeS005G023082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04AtanDown ^ 2) 3 q11EdgeS005G023082F04AtanP3 q11EdgeS005G023082F04AtanP4 q11EdgeS005G023082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b260f412a541840 : q11EdgeS005G023082F04AtanP5 = N3.frac (9863501051115891316561075918276045514420528327603325438908430476501465504923367913568817305342900003350456249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanP5_exact : (q11EdgeS005G023082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G023082F04AtanP5 = N3.frac (9863501051115891316561075918276045514420528327603325438908430476501465504923367913568817305342900003350456249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b260f412a541840
  have hBridge2 : q11EdgeS005G023082F04AtanP4 = N3.frac (1567562538373339188355310710435587705914412709666814199461509151098125325881879885260001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1dcb8b14cf495d2e
  have hBridge3 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge10 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1567562538373339188355310710435587705914412709666814199461509151098125325881879885260001 : Int) * (6292253616465760716249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9863501051115891316561075918276045514420528327603325438908430476501465504923367913568817305342900003350456249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F04AtanP4 * (q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (9863501051115891316561075918276045514420528327603325438908430476501465504923367913568817305342900003350456249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9863501051115891316561075918276045514420528327603325438908430476501465504923367913568817305342900003350456249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9863501051115891316561075918276045514420528327603325438908430476501465504923367913568817305342900003350456249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F04AtanP4 * (q11EdgeS005G023082F04AtanDown ^ 2)) = q11EdgeS005G023082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04AtanDown ^ 2) 4 q11EdgeS005G023082F04AtanP4 q11EdgeS005G023082F04AtanP5 q11EdgeS005G023082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_702a4505a1b69e2d : q11EdgeS005G023082F04AtanP6 = N3.frac (62063650159897799285984932531930494189543465862088286038649877732631182224113070494323040429668395739896655688127339386295177890001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanP6_exact : (q11EdgeS005G023082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G023082F04AtanP6 = N3.frac (62063650159897799285984932531930494189543465862088286038649877732631182224113070494323040429668395739896655688127339386295177890001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_702a4505a1b69e2d
  have hBridge2 : q11EdgeS005G023082F04AtanP5 = N3.frac (9863501051115891316561075918276045514420528327603325438908430476501465504923367913568817305342900003350456249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b260f412a541840
  have hBridge3 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79323726693 : Int) * (-79323726693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6292253616465760716249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F04AtanDown ^ 2) = (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanDown) := pow_two q11EdgeS005G023082F04AtanDown
  have hBridge10 : (q11EdgeS005G023082F04AtanDown ^ 2) = N3.frac (6292253616465760716249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9863501051115891316561075918276045514420528327603325438908430476501465504923367913568817305342900003350456249 : Int) * (6292253616465760716249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (62063650159897799285984932531930494189543465862088286038649877732631182224113070494323040429668395739896655688127339386295177890001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F04AtanP5 * (q11EdgeS005G023082F04AtanDown ^ 2)) = N3.frac (62063650159897799285984932531930494189543465862088286038649877732631182224113070494323040429668395739896655688127339386295177890001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62063650159897799285984932531930494189543465862088286038649877732631182224113070494323040429668395739896655688127339386295177890001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (62063650159897799285984932531930494189543465862088286038649877732631182224113070494323040429668395739896655688127339386295177890001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F04AtanP5 * (q11EdgeS005G023082F04AtanDown ^ 2)) = q11EdgeS005G023082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F04AtanDown ^ 2) 5 q11EdgeS005G023082F04AtanP5 q11EdgeS005G023082F04AtanP6 q11EdgeS005G023082F04AtanP5_exact hBridge19
def q11EdgeS005G023082F04AtanSeries : QI := ⟨((-1237238220608995573230186154410733034391338346788655213166125308349793199104684970811485749705202748365850917413050554886709565893530447753414397431795701767413 : Rat) / (5005 * 2 ^ 520)), ((-1237238220593367430933437015944608022553936770676140571358860271774282504185447279809824406207190386363102476327459156774016386048514596640698166466916766982923 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G023082F04AtanShifted : QI := ⟨((283364151507625321077218691202787967236370921994819557788087713321160716541392713877517592450598396326542641451632434240541217982406191535095656884610246780744793592073021211 : Rat) / (477313995361328125 * 2 ^ 520)), ((283364151509115736872650538847124544981893038618880857575580328091356480939324478538818727240152766304839097987649087126012042022202087379287401356619668757480092989693892837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G023082F04AtanPositive : QI := ⟨((2290121734986495033124345975360141950232488385151333204411951041538934313970086816195470822504279161638124993789890145586235648584434812110390795529893102814018231424988997403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2290121734987985448927969483000738623007718508991705571077865803029352848003700517505432532119336229690016833731952373624976566551259927032283106186408602986869485462902282469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G023082F04AtanValue : QI := ⟨((768469235109 : Rat) / 549755813888), ((384234617555 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a5cdce900e789382 : q11EdgeS005G023082F04AtanSeries.lo = N3.frac (-1237238220608995573230186154410733034391338346788655213166125308349793199104684970811485749705202748365850917413050554886709565893530447753414397431795701767413) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b95cc98bc299c7ae : q11EdgeS005G023082F04AtanSeries.hi = N3.frac (-1237238220593367430933437015944608022553936770676140571358860271774282504185447279809824406207190386363102476327459156774016386048514596640698166466916766982923) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanSeries_exact : atser q11EdgeS005G023082F04AtanRatio = q11EdgeS005G023082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082F04AtanRatio q11EdgeS005G023082F04AtanDown q11EdgeS005G023082F04AtanUp q11EdgeS005G023082F04AtanH0 q11EdgeS005G023082F04AtanP6 q11EdgeS005G023082F04AtanSeries
    q11EdgeS005G023082F04AtanDown_exact q11EdgeS005G023082F04AtanUp_exact q11EdgeS005G023082F04AtanH0_exact q11EdgeS005G023082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F04AtanDown = N3.frac (-79323726693) (1099511627776) := by simp only [q11EdgeS005G023082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082F04AtanUp = N3.frac (-19830931673) (274877906944) := by simp only [q11EdgeS005G023082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082F04AtanH0 = N3.frac (992446747469702756235187988502412882002399563582806917248676420812140707096428460817846119416972122627168543283740357530037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21e1abf4263d5eaa
  have hBridge7 : q11EdgeS005G023082F04AtanP6 = N3.frac (62063650159897799285984932531930494189543465862088286038649877732631182224113070494323040429668395739896655688127339386295177890001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_702a4505a1b69e2d
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-79323726693 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-79323726693 : Int) * (992446747469702756235187988502412882002399563582806917248676420812140707096428460817846119416972122627168543283740357530037 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-78724574553643490733548853629441825823000801551825051777623875920495706545976856822341484833562537160877598663886360871486759526177641 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanH0) = N3.frac (-78724574553643490733548853629441825823000801551825051777623875920495706545976856822341484833562537160877598663886360871486759526177641) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G023082F04AtanDown) = N3.frac (79323726693) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-79323726693) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (79323726693 : Int) * (62063650159897799285984932531930494189543465862088286038649877732631182224113070494323040429668395739896655688127339386295177890001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4923120022853698779373639333478899016763770424488266831966670535981102426515025078220723267095805112291327831869736914459733040770255741496693 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G023082F04AtanDown) * q11EdgeS005G023082F04AtanP6) = N3.frac (4923120022853698779373639333478899016763770424488266831966670535981102426515025078220723267095805112291327831869736914459733040770255741496693) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4923120022853698779373639333478899016763770424488266831966670535981102426515025078220723267095805112291327831869736914459733040770255741496693 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4923120022853698779373639333478899016763770424488266831966670535981102426515025078220723267095805112291327831869736914459733040770255741496693 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G023082F04AtanDown) * q11EdgeS005G023082F04AtanP6) / (13 : Rat)) = N3.frac (4923120022853698779373639333478899016763770424488266831966670535981102426515025078220723267095805112291327831869736914459733040770255741496693) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-78724574553643490733548853629441825823000801551825051777623875920495706545976856822341484833562537160877598663886360871486759526177641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4923120022853698779373639333478899016763770424488266831966670535981102426515025078220723267095805112291327831869736914459733040770255741496693 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1237238220608995573230186154410733034391338346788655213166125308349793199104684970811485749705202748365850917413050554886709565893530447753414397431795701767413 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanH0) - (((-q11EdgeS005G023082F04AtanDown) * q11EdgeS005G023082F04AtanP6) / (13 : Rat))) = N3.frac (-1237238220608995573230186154410733034391338346788655213166125308349793199104684970811485749705202748365850917413050554886709565893530447753414397431795701767413) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-78724574553643490733548853629441825823000801551825051777623875920495706545976856822341484833562537160877598663886360871486759526177641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4923120022853698779373639333478899016763770424488266831966670535981102426515025078220723267095805112291327831869736914459733040770255741496693 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1237238220608991782427768557062672916689051568036412305062898452384332584768372265362617333135892518408935253643114090564279026196106313758973004334874749313803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanH0) + (((-q11EdgeS005G023082F04AtanDown) * q11EdgeS005G023082F04AtanP6) / (13 : Rat))) = N3.frac (-1237238220608991782427768557062672916689051568036412305062898452384332584768372265362617333135892518408935253643114090564279026196106313758973004334874749313803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-19830931673 : Int) * 1099511627776 - (-79323726693 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G023082F04AtanUp - q11EdgeS005G023082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1237238220608991782427768557062672916689051568036412305062898452384332584768372265362617333135892518408935253643114090564279026196106313758973004334874749313803 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1237238220593367430933437015944608022553936770676140571358860271774282504185447279809824406207190386363102476327459156774016386048514596640698166466916766982923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanH0) + (((-q11EdgeS005G023082F04AtanDown) * q11EdgeS005G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G023082F04AtanUp - q11EdgeS005G023082F04AtanDown)) = N3.frac (-1237238220593367430933437015944608022553936770676140571358860271774282504185447279809824406207190386363102476327459156774016386048514596640698166466916766982923) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G023082F04AtanSeries.lo = N3.frac (-1237238220608995573230186154410733034391338346788655213166125308349793199104684970811485749705202748365850917413050554886709565893530447753414397431795701767413) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5cdce900e789382
  have hBridge53 : q11EdgeS005G023082F04AtanSeries.hi = N3.frac (-1237238220593367430933437015944608022553936770676140571358860271774282504185447279809824406207190386363102476327459156774016386048514596640698166466916766982923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b95cc98bc299c7ae
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1237238220608995573230186154410733034391338346788655213166125308349793199104684970811485749705202748365850917413050554886709565893530447753414397431795701767413 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1237238220608995573230186154410733034391338346788655213166125308349793199104684970811485749705202748365850917413050554886709565893530447753414397431795701767413 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanH0) - (((-q11EdgeS005G023082F04AtanDown) * q11EdgeS005G023082F04AtanP6) / (13 : Rat))) = q11EdgeS005G023082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1237238220593367430933437015944608022553936770676140571358860271774282504185447279809824406207190386363102476327459156774016386048514596640698166466916766982923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1237238220593367430933437015944608022553936770676140571358860271774282504185447279809824406207190386363102476327459156774016386048514596640698166466916766982923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G023082F04AtanDown * q11EdgeS005G023082F04AtanH0) + (((-q11EdgeS005G023082F04AtanDown) * q11EdgeS005G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G023082F04AtanUp - q11EdgeS005G023082F04AtanDown)) = q11EdgeS005G023082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dc0d2a351423cbb9 : q11EdgeS005G023082F04AtanShifted.lo = N3.frac (283364151507625321077218691202787967236370921994819557788087713321160716541392713877517592450598396326542641451632434240541217982406191535095656884610246780744793592073021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_426900efc3092dce : q11EdgeS005G023082F04AtanShifted.hi = N3.frac (283364151509115736872650538847124544981893038618880857575580328091356480939324478538818727240152766304839097987649087126012042022202087379287401356619668757480092989693892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanShifted_exact : atanS q11EdgeS005G023082F04AtanReduced = q11EdgeS005G023082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082F04AtanReduced q11EdgeS005G023082F04AtanRatio q11EdgeS005G023082F04AtanIndex q11EdgeS005G023082F04AtanSeries q11EdgeS005G023082F04AtanShifted
    q11EdgeS005G023082F04AtanIndex_exact q11EdgeS005G023082F04AtanRatio_exact q11EdgeS005G023082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082F04AtanSeries.lo = N3.frac (-1237238220608995573230186154410733034391338346788655213166125308349793199104684970811485749705202748365850917413050554886709565893530447753414397431795701767413) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5cdce900e789382
  have hBridge9 : q11EdgeS005G023082F04AtanSeries.hi = N3.frac (-1237238220593367430933437015944608022553936770676140571358860271774282504185447279809824406207190386363102476327459156774016386048514596640698166466916766982923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b95cc98bc299c7ae
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1237238220608995573230186154410733034391338346788655213166125308349793199104684970811485749705202748365850917413050554886709565893530447753414397431795701767413 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (283364151507625321077218691202787967236370921994819557788087713321160716541392713877517592450598396326542641451632434240541217982406191535095656884610246780744793592073021211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G023082F04AtanSeries.lo) = N3.frac (283364151507625321077218691202787967236370921994819557788087713321160716541392713877517592450598396326542641451632434240541217982406191535095656884610246780744793592073021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1237238220593367430933437015944608022553936770676140571358860271774282504185447279809824406207190386363102476327459156774016386048514596640698166466916766982923 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (283364151509115736872650538847124544981893038618880857575580328091356480939324478538818727240152766304839097987649087126012042022202087379287401356619668757480092989693892837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G023082F04AtanSeries.hi) = N3.frac (283364151509115736872650538847124544981893038618880857575580328091356480939324478538818727240152766304839097987649087126012042022202087379287401356619668757480092989693892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082F04AtanShifted.lo = N3.frac (283364151507625321077218691202787967236370921994819557788087713321160716541392713877517592450598396326542641451632434240541217982406191535095656884610246780744793592073021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc0d2a351423cbb9
  have hBridge21 : q11EdgeS005G023082F04AtanShifted.hi = N3.frac (283364151509115736872650538847124544981893038618880857575580328091356480939324478538818727240152766304839097987649087126012042022202087379287401356619668757480092989693892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_426900efc3092dce
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (283364151507625321077218691202787967236370921994819557788087713321160716541392713877517592450598396326542641451632434240541217982406191535095656884610246780744793592073021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (283364151507625321077218691202787967236370921994819557788087713321160716541392713877517592450598396326542641451632434240541217982406191535095656884610246780744793592073021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G023082F04AtanSeries.lo) = q11EdgeS005G023082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (283364151509115736872650538847124544981893038618880857575580328091356480939324478538818727240152766304839097987649087126012042022202087379287401356619668757480092989693892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (283364151509115736872650538847124544981893038618880857575580328091356480939324478538818727240152766304839097987649087126012042022202087379287401356619668757480092989693892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G023082F04AtanSeries.hi) = q11EdgeS005G023082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_53660f8611ea5726 : q11EdgeS005G023082F04AtanPositive.lo = N3.frac (2290121734986495033124345975360141950232488385151333204411951041538934313970086816195470822504279161638124993789890145586235648584434812110390795529893102814018231424988997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4dc5ba7ccc63622b : q11EdgeS005G023082F04AtanPositive.hi = N3.frac (2290121734987985448927969483000738623007718508991705571077865803029352848003700517505432532119336229690016833731952373624976566551259927032283106186408602986869485462902282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F04AtanPositive_exact : atanP q11EdgeS005G023082F04AtanMagnitude = q11EdgeS005G023082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082F04AtanMagnitude q11EdgeS005G023082F04AtanReduced q11EdgeS005G023082F04AtanShifted q11EdgeS005G023082F04AtanPositive
    q11EdgeS005G023082F04AtanReduced_exact q11EdgeS005G023082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F04AtanMagnitude = N3.frac (152891472328433299395341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 26710827964350000000000 < (152891472328433299395341 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G023082F04AtanShifted.lo = N3.frac (283364151507625321077218691202787967236370921994819557788087713321160716541392713877517592450598396326542641451632434240541217982406191535095656884610246780744793592073021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc0d2a351423cbb9
  have hBridge24 : q11EdgeS005G023082F04AtanShifted.hi = N3.frac (283364151509115736872650538847124544981893038618880857575580328091356480939324478538818727240152766304839097987649087126012042022202087379287401356619668757480092989693892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_426900efc3092dce
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (283364151509115736872650538847124544981893038618880857575580328091356480939324478538818727240152766304839097987649087126012042022202087379287401356619668757480092989693892837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2290121734986495033124345975360141950232488385151333204411951041538934313970086816195470822504279161638124993789890145586235648584434812110390795529893102814018231424988997403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082F04AtanShifted.hi) = N3.frac (2290121734986495033124345975360141950232488385151333204411951041538934313970086816195470822504279161638124993789890145586235648584434812110390795529893102814018231424988997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (283364151507625321077218691202787967236370921994819557788087713321160716541392713877517592450598396326542641451632434240541217982406191535095656884610246780744793592073021211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2290121734987985448927969483000738623007718508991705571077865803029352848003700517505432532119336229690016833731952373624976566551259927032283106186408602986869485462902282469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082F04AtanShifted.lo) = N3.frac (2290121734987985448927969483000738623007718508991705571077865803029352848003700517505432532119336229690016833731952373624976566551259927032283106186408602986869485462902282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G023082F04AtanPositive.lo = N3.frac (2290121734986495033124345975360141950232488385151333204411951041538934313970086816195470822504279161638124993789890145586235648584434812110390795529893102814018231424988997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53660f8611ea5726
  have hBridge46 : q11EdgeS005G023082F04AtanPositive.hi = N3.frac (2290121734987985448927969483000738623007718508991705571077865803029352848003700517505432532119336229690016833731952373624976566551259927032283106186408602986869485462902282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dc5ba7ccc63622b
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2290121734986495033124345975360141950232488385151333204411951041538934313970086816195470822504279161638124993789890145586235648584434812110390795529893102814018231424988997403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2290121734986495033124345975360141950232488385151333204411951041538934313970086816195470822504279161638124993789890145586235648584434812110390795529893102814018231424988997403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082F04AtanShifted.hi) = q11EdgeS005G023082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2290121734987985448927969483000738623007718508991705571077865803029352848003700517505432532119336229690016833731952373624976566551259927032283106186408602986869485462902282469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2290121734987985448927969483000738623007718508991705571077865803029352848003700517505432532119336229690016833731952373624976566551259927032283106186408602986869485462902282469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082F04AtanShifted.lo) = q11EdgeS005G023082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G023082F04AtanValue_exact : atanI q11EdgeS005G023082F04AtanArgument = q11EdgeS005G023082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082F04AtanArgument q11EdgeS005G023082F04AtanMagnitude q11EdgeS005G023082F04AtanPositive q11EdgeS005G023082F04AtanValue
    q11EdgeS005G023082F04AtanMagnitude_exact q11EdgeS005G023082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F04AtanArgument = N3.frac (152891472328433299395341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 26710827964350000000000 ≤ (152891472328433299395341 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G023082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082F04AtanPositive.lo = N3.frac (2290121734986495033124345975360141950232488385151333204411951041538934313970086816195470822504279161638124993789890145586235648584434812110390795529893102814018231424988997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53660f8611ea5726
  have hBridge10 : q11EdgeS005G023082F04AtanPositive.hi = N3.frac (2290121734987985448927969483000738623007718508991705571077865803029352848003700517505432532119336229690016833731952373624976566551259927032283106186408602986869485462902282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dc5ba7ccc63622b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1536938470218 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2290121734986495033124345975360141950232488385151333204411951041538934313970086816195470822504279161638124993789890145586235648584434812110390795529893102814018231424988997403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 602832007742707531136914461421931238610078072339054548897537426264198234474613211419831967273618506979987172085766017944439108228438557820274609359925841430328577462766665728 rfl
  have hInt13 : (2290121734986495033124345975360141950232488385151333204411951041538934313970086816195470822504279161638124993789890145586235648584434812110390795529893102814018231424988997403 : Int) * 1099511627776 < ((1536938470218 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1035499991509311474804686981840282137074351271705499378238849903467916730625926403299244713935496523674031613320077797595674128672777081402916318698556846569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G023082F04AtanPositive.lo) = N3.frac (1536938470218) 1099511627776 := root129_rdn_cert (1536938470218 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1536938470220 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2290121734987985448927969483000738623007718508991705571077865803029352848003700517505432532119336229690016833731952373624976566551259927032283106186408602986869485462902282469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 603229514795846570166533881142614699643533987103962004158032279350339096266336459783982538934105647314462267841256905644692345815304506720312496527934843779257458715938258943 rfl
  have hInt17 : (2290121734987985448927969483000738623007718508991705571077865803029352848003700517505432532119336229690016833731952373624976566551259927032283106186408602986869485462902282469 : Int) * 1099511627776 ≤ (1536938470220 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1035102484456172435775067562119598676040895356940591922978355050381775868834203154935094142275009383339556517564586909895420891085911132502878431530547844220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G023082F04AtanPositive.hi) = N3.frac (1536938470220) 1099511627776 := root129_rup_cert (1536938470220 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G023082F04AtanValue.lo = N3.frac (768469235109) (549755813888) := by simp only [q11EdgeS005G023082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G023082F04AtanValue.hi = N3.frac (384234617555) (274877906944) := by simp only [q11EdgeS005G023082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1536938470218 : Int) * 549755813888 = (768469235109 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G023082F04AtanPositive.lo) = q11EdgeS005G023082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1536938470220 : Int) * 274877906944 = (384234617555 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G023082F04AtanPositive.hi) = q11EdgeS005G023082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G023082F04 : EV := ⟨⟨((4262271802733 : Rat) / 1099511627776), ((4262271803189 : Rat) / 1099511627776)⟩, ⟨((1728953284001 : Rat) / 1099511627776), ((3457906568193 : Rat) / 2199023255552)⟩, ⟨((768469235109 : Rat) / 549755813888), ((384234617555 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G023082F04AtU_exact : edge q11EdgeS005G023082F04U q11EdgeS005G023082Y = q11EdgeS005G023082F04 := by
  refine q11Edge082_exact q11EdgeS005G023082F04U q11EdgeS005G023082Y q11EdgeS005G023082F04LogArgument q11EdgeS005G023082F04AtanArgument q11EdgeS005G023082F04LogValue q11EdgeS005G023082F04AtanValue q11EdgeS005G023082F04
    q11EdgeS005G023082F04LogArgument_exact q11EdgeS005G023082F04AtanArgument_exact q11EdgeS005G023082F04LogValue_exact q11EdgeS005G023082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F04U = N3.frac (152891472328433299395341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (32210325147922502045000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 32210325147922502045000 ≤ (152891472328433299395341 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G023082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082F04LogValue.lo = N3.frac (1728953284001) (549755813888) := by simp only [q11EdgeS005G023082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082F04LogValue.hi = N3.frac (3457906568193) (1099511627776) := by simp only [q11EdgeS005G023082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1728953284001 : Int) * (1099511627776 : Int) = (1728953284001 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.lo) = N3.frac (1728953284001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3457906568193 : Int) * (2199023255552 : Int) = (3457906568193 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.hi) = N3.frac (3457906568193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082F04AtanValue.lo = N3.frac (768469235109) (549755813888) := by simp only [q11EdgeS005G023082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082F04AtanValue.hi = N3.frac (384234617555) (274877906944) := by simp only [q11EdgeS005G023082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1728953284001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (629441656225 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.lo) - (1 : Rat)) = N3.frac (629441656225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (152891472328433299395341 : Int) * (629441656225 : Int) * (1416625081383459928327865552076800 : Int) = (3849450462603512525233789203545909 : Int) * 32210325147922502045000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.lo) - (1 : Rat))) = N3.frac (3849450462603512525233789203545909) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (768469235109 : Int) * (27668458620770701725153624064 : Int) = (32072577398268956281818984375 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082F04AtanValue.lo) = N3.frac (32072577398268956281818984375) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (38287164361715133198050420326400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3849450462603512525233789203545909 : Int) * 27668458620770701725153624064 + (32072577398268956281818984375 : Int) * 1416625081383459928327865552076800) * (38287164361715133198050420326400 : Int) = (148420714199861705050349221717457 : Int) * 1416625081383459928327865552076800 * 27668458620770701725153624064 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F04AtanValue.lo)) = N3.frac (148420714199861705050349221717457) (38287164361715133198050420326400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3457906568193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1258883312641 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.hi) - (1 : Rat)) = N3.frac (1258883312641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (152891472328433299395341 : Int) * (1258883312641 : Int) * (70831254069172996416393277603840000 : Int) = (192472523159377897476420220361805581 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.hi) - (1 : Rat))) = N3.frac (192472523159377897476420220361805581) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (384234617555 : Int) * (13834229310385350862576812032 : Int) = (16036288699155345975256640625 : Int) * 6442065029584500409 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082F04AtanValue.hi) = N3.frac (16036288699155345975256640625) (13834229310385350862576812032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((192472523159377897476420220361805581 : Int) * 13834229310385350862576812032 + (16036288699155345975256640625 : Int) * 70831254069172996416393277603840000) * (70831254069172996416393277603840000 : Int) = (274578321299053268869734220361805581 : Int) * 70831254069172996416393277603840000 * 13834229310385350862576812032 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F04AtanValue.hi)) = N3.frac (274578321299053268869734220361805581) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (38287164361715133198050420326400 : Nat) := by decide +kernel
  have hInt79 : (4262271802733 : Int) * 38287164361715133198050420326400 ≤ (148420714199861705050349221717457 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (148420714199861705050349221717457 : Int) * 1099511627776 < ((4262271802733 : Int)+1) * 38287164361715133198050420326400 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F04AtanValue.lo))) = N3.frac (4262271802733) 1099511627776 := root129_rdn_cert (4262271802733 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt83 : ((4262271803189 : Int)-1) * 70831254069172996416393277603840000 < (274578321299053268869734220361805581 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (274578321299053268869734220361805581 : Int) * 1099511627776 ≤ (4262271803189 : Int) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F04AtanValue.hi))) = N3.frac (4262271803189) 1099511627776 := root129_rup_cert (4262271803189 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082F04.g.lo = N3.frac (4262271802733) (1099511627776) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4262271802733 : Int) * 1099511627776 = (4262271802733 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F04AtanValue.lo))) = q11EdgeS005G023082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082F04.g.hi = N3.frac (4262271803189) (1099511627776) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4262271803189 : Int) * 1099511627776 = (4262271803189 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F04AtanValue.hi))) = q11EdgeS005G023082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082F04.l.lo = N3.frac (1728953284001) (1099511627776) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1728953284001 : Int) * 1099511627776 = (1728953284001 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.lo) = q11EdgeS005G023082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082F04.l.hi = N3.frac (3457906568193) (2199023255552) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3457906568193 : Int) * 2199023255552 = (3457906568193 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F04LogValue.hi) = q11EdgeS005G023082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082F04.a.lo = N3.frac (768469235109) (549755813888) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (768469235109 : Int) * 549755813888 = (768469235109 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082F04AtanValue.lo = q11EdgeS005G023082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082F04.a.hi = N3.frac (384234617555) (274877906944) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (384234617555 : Int) * 274877906944 = (384234617555 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082F04AtanValue.hi = q11EdgeS005G023082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082F04_exact : edge (q11EdgeS005G023082X + frequencyEdge 4) q11EdgeS005G023082Y = q11EdgeS005G023082F04 := by
  rw [q11EdgeS005G023082F04U_exact]
  exact q11EdgeS005G023082F04AtU_exact

end Li2Lean.P0.Q11Data
end
