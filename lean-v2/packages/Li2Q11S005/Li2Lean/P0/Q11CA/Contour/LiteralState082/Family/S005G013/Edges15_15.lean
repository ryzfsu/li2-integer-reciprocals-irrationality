/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G013.Coordinates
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

def q11EdgeS005G013082E2U : Rat := ((-258433625754247440319 : Rat) / 213081574157867845000)
def q11EdgeS005G013082E2LogArgument : Rat := ((122079014744023516957086416477763466821761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082E2AtanArgument : Rat := ((-258433625754247440319 : Rat) / 235140544831250000000)
theorem q11EdgeS005G013082E2U_exact : q11EdgeS005G013082X - 2 = q11EdgeS005G013082E2U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 1 - (2 : Int) * 213081574157867845000) * (213081574157867845000 : Int) = (-258433625754247440319 : Int) * 213081574157867845000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X - (2 : Rat)) = N3.frac (-258433625754247440319) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082E2U = N3.frac (-258433625754247440319) (213081574157867845000) := by simp only [q11EdgeS005G013082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-258433625754247440319 : Int) * 213081574157867845000 = (-258433625754247440319 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X - (2 : Rat)) = q11EdgeS005G013082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082E2LogArgument_exact : q11EdgeS005G013082E2U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082E2LogArgument := by
  have hBridge1 : q11EdgeS005G013082E2U = N3.frac (-258433625754247440319) (213081574157867845000) := by simp only [q11EdgeS005G013082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-258433625754247440319 : Int) * (-258433625754247440319 : Int) * (45403757245594933818098316484944025000000 : Int) = (66787938920486425866109853977763466821761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E2U * q11EdgeS005G013082E2U) = N3.frac (66787938920486425866109853977763466821761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2U ^ 2) = (q11EdgeS005G013082E2U * q11EdgeS005G013082E2U) := pow_two q11EdgeS005G013082E2U
  have hBridge8 : (q11EdgeS005G013082E2U ^ 2) = N3.frac (66787938920486425866109853977763466821761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47028108966250000 : Int) * (47028108966250000 : Int) * (1816150289823797352723932659397761 : Int) = (2211643032941483643639062500000000 : Int) * 42616314831573569 * 42616314831573569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G013082Y * q11EdgeS005G013082Y) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G013082Y ^ 2) = (q11EdgeS005G013082Y * q11EdgeS005G013082Y) := pow_two q11EdgeS005G013082Y
  have hBridge16 : (q11EdgeS005G013082Y ^ 2) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := hBridge15.trans hBridge14
  have hInt17 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((66787938920486425866109853977763466821761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (122079014744023516957086416477763466821761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082E2U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (122079014744023516957086416477763466821761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082E2LogArgument = N3.frac (122079014744023516957086416477763466821761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (122079014744023516957086416477763466821761 : Int) * 45403757245594933818098316484944025000000 = (122079014744023516957086416477763466821761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082E2U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082E2AtanArgument_exact : q11EdgeS005G013082E2U / q11EdgeS005G013082Y = q11EdgeS005G013082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G013082E2U = N3.frac (-258433625754247440319) (213081574157867845000) := by simp only [q11EdgeS005G013082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-258433625754247440319 : Int) * 42616314831573569 * (235140544831250000000 : Int) = (-258433625754247440319 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E2U / q11EdgeS005G013082Y) = N3.frac (-258433625754247440319) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082E2AtanArgument = N3.frac (-258433625754247440319) (235140544831250000000) := by simp only [q11EdgeS005G013082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-258433625754247440319 : Int) * 235140544831250000000 = (-258433625754247440319 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082E2U / q11EdgeS005G013082Y) = q11EdgeS005G013082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082E2LogK : Int := 2
def q11EdgeS005G013082E2LogDown : Rat := ((739075928741 : Rat) / 1099511627776)
def q11EdgeS005G013082E2LogUp : Rat := ((369537964371 : Rat) / 549755813888)
def q11EdgeS005G013082E2LogY : Rat := ((-360435699035 : Rat) / 1838587556517)
theorem q11EdgeS005G013082E2LogK_exact : logRed q11EdgeS005G013082E2LogArgument = q11EdgeS005G013082E2LogK := by
  have hBridge1 : q11EdgeS005G013082E2LogArgument = N3.frac (122079014744023516957086416477763466821761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-530604459908272801626063482301870940159 : Int) * 122079014744023516957086416477763466821761 + (1426658796848166059180142310633006628670 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082E2LogArgument.num = (122079014744023516957086416477763466821761 : Int) ∧ q11EdgeS005G013082E2LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (-530604459908272801626063482301870940159) (1426658796848166059180142310633006628670) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 122079014744023516957086416477763466821761 := by decide +kernel
  have hInt6 : (122079014744023516957086416477763466821761 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 122079014744023516957086416477763466821761 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45403757245594933818098316484944025000000 := by decide +kernel
  have hInt9 : (45403757245594933818098316484944025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 45403757245594933818098316484944025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (90807514491189867636196632969888050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (122079014744023516957086416477763466821761 : Int) * 1 * (90807514491189867636196632969888050000000 : Int) = (122079014744023516957086416477763466821761 : Int) * 45403757245594933818098316484944025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082E2LogArgument / pow2z (1 : Int)) = N3.frac (122079014744023516957086416477763466821761) (90807514491189867636196632969888050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (90807514491189867636196632969888050000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 90807514491189867636196632969888050000000 < (122079014744023516957086416477763466821761 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G013082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 122079014744023516957086416477763466821761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G013082E2LogArgument (1) he hBridge42
theorem q11EdgeS005G013082E2LogDown_exact : rdn (q11EdgeS005G013082E2LogArgument / pow2z q11EdgeS005G013082E2LogK) = q11EdgeS005G013082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G013082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G013082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E2LogArgument = N3.frac (122079014744023516957086416477763466821761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (181615028982379735272393265939776100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (122079014744023516957086416477763466821761 : Int) * 1 * (181615028982379735272393265939776100000000 : Int) = (122079014744023516957086416477763466821761 : Int) * 45403757245594933818098316484944025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E2LogArgument / pow2z q11EdgeS005G013082E2LogK) = N3.frac (122079014744023516957086416477763466821761) (181615028982379735272393265939776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (181615028982379735272393265939776100000000 : Nat) := by decide +kernel
  have hInt17 : (739075928741 : Int) * 181615028982379735272393265939776100000000 ≤ (122079014744023516957086416477763466821761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (122079014744023516957086416477763466821761 : Int) * 1099511627776 < ((739075928741 : Int)+1) * 181615028982379735272393265939776100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082E2LogArgument / pow2z q11EdgeS005G013082E2LogK)) = N3.frac (739075928741) 1099511627776 := root129_rdn_cert (739075928741 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082E2LogDown = N3.frac (739075928741) (1099511627776) := by simp only [q11EdgeS005G013082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (739075928741 : Int) * 1099511627776 = (739075928741 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082E2LogArgument / pow2z q11EdgeS005G013082E2LogK)) = q11EdgeS005G013082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082E2LogUp_exact : rup (q11EdgeS005G013082E2LogArgument / pow2z q11EdgeS005G013082E2LogK) = q11EdgeS005G013082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G013082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G013082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E2LogArgument = N3.frac (122079014744023516957086416477763466821761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (181615028982379735272393265939776100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (122079014744023516957086416477763466821761 : Int) * 1 * (181615028982379735272393265939776100000000 : Int) = (122079014744023516957086416477763466821761 : Int) * 45403757245594933818098316484944025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E2LogArgument / pow2z q11EdgeS005G013082E2LogK) = N3.frac (122079014744023516957086416477763466821761) (181615028982379735272393265939776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (181615028982379735272393265939776100000000 : Nat) := by decide +kernel
  have hInt17 : ((739075928742 : Int)-1) * 181615028982379735272393265939776100000000 < (122079014744023516957086416477763466821761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (122079014744023516957086416477763466821761 : Int) * 1099511627776 ≤ (739075928742 : Int) * 181615028982379735272393265939776100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082E2LogArgument / pow2z q11EdgeS005G013082E2LogK)) = N3.frac (739075928742) 1099511627776 := root129_rup_cert (739075928742 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082E2LogUp = N3.frac (369537964371) (549755813888) := by simp only [q11EdgeS005G013082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (739075928742 : Int) * 549755813888 = (369537964371 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082E2LogArgument / pow2z q11EdgeS005G013082E2LogK)) = q11EdgeS005G013082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082E2LogY_exact : logCoordinate q11EdgeS005G013082E2LogDown = q11EdgeS005G013082E2LogY := by
  have hBridge1 : q11EdgeS005G013082E2LogDown = N3.frac (739075928741) (1099511627776) := by simp only [q11EdgeS005G013082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((739075928741 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-360435699035 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082E2LogDown - (1 : Rat)) = N3.frac (-360435699035) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((739075928741 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1838587556517 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082E2LogDown + (1 : Rat)) = N3.frac (1838587556517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-360435699035 : Int) * 1099511627776 * (1838587556517 : Int) = (-360435699035 : Int) * 1099511627776 * (1838587556517 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082E2LogDown - (1 : Rat)) / (q11EdgeS005G013082E2LogDown + (1 : Rat))) = N3.frac (-360435699035) (1838587556517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082E2LogDown = ((q11EdgeS005G013082E2LogDown - (1 : Rat)) / (q11EdgeS005G013082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082E2LogDown = N3.frac (-360435699035) (1838587556517) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-360435699035 : Int) * 1838587556517 = (-360435699035 : Int) * 1838587556517 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082E2LogDown = q11EdgeS005G013082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082E2LogH0 : Rat := ((11478127819232536970414206669202165119706708526706077133587310873281306385398042315973613540665315957601520109611624941172116 : Rat) / 11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191)
def q11EdgeS005G013082E2LogH1 : Rat := ((1143668821540602991130507822087970184159287701315523751929918866920730438219223524993327955476928293 : Rat) / 3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319)
def q11EdgeS005G013082E2LogH2 : Rat := ((1019516136254581295037515922718015907091968866494540316731148386255585092896 : Rat) / 4957301963239885784149894946367014514706213638910730195556663294889599356355)
def q11EdgeS005G013082E2LogH3 : Rat := ((43191290675307188326448445221012504736193473866477 : Rat) / 293296402771657423586936239963955736917797229319039)
def q11EdgeS005G013082E2LogH4 : Rat := ((1420506343371123009639452 : Rat) / 12394815410923559786961393)
def q11EdgeS005G013082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082E2LogP1 : Rat := ((129913893138849099931225 : Rat) / 3380404202979152669171289)
def q11EdgeS005G013082E2LogP2 : Rat := ((16877619630492303242502016569561306299730000625 : Rat) / 11427132575519120399491022336258015724070021921521)
def q11EdgeS005G013082E2LogP3 : Rat := ((2192637273113918915445390604963593196928947815056445114016756707015625 : Rat) / 38628326986284824292077103478184528686022443939564131393948025674464410569)
def q11EdgeS005G013082E2LogP4 : Rat := ((284854044391579150639371732820604326719248964351162845451511198342377296549705774662500390625 : Rat) / 130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441)
def q11EdgeS005G013082E2LogP5 : Rat := ((37006497883256591552734196626890912279100132291414393135537860030883580303420642011348940366599421460516223134765625 : Rat) / 441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449)
def q11EdgeS005G013082E2LogP6 : Rat := ((4807658211448442249223575192270640557326945317910233975018914661074771140313037826537355853780013515008884693694553893042507496093994140625 : Rat) / 1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761)
theorem q11EdgeS005G013082E2LogH6_exact : hsum (q11EdgeS005G013082E2LogY ^ 2) 6 0 = q11EdgeS005G013082E2LogH6 := by
  have hBridge1 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge8 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082E2LogH5_exact : hsum (q11EdgeS005G013082E2LogY ^ 2) 5 1 = q11EdgeS005G013082E2LogH5 := by
  have hBridge1 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge8 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129913893138849099931225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3380404202979152669171289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH6)) = q11EdgeS005G013082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 5 0 q11EdgeS005G013082E2LogH6 q11EdgeS005G013082E2LogH5 q11EdgeS005G013082E2LogH6_exact hBridge32
theorem q11EdgeS005G013082E2LogH4_exact : hsum (q11EdgeS005G013082E2LogY ^ 2) 4 2 = q11EdgeS005G013082E2LogH4 := by
  have hBridge1 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge8 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E2LogH4 = N3.frac (1420506343371123009639452) (12394815410923559786961393) := by simp only [q11EdgeS005G013082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37184446232770679360884179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129913893138849099931225 : Int) * (1 : Int) * (37184446232770679360884179 : Int) = (129913893138849099931225 : Int) * 3380404202979152669171289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH5) = N3.frac (129913893138849099931225) (37184446232770679360884179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37184446232770679360884179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12394815410923559786961393 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37184446232770679360884179 + (129913893138849099931225 : Int) * 9) * (12394815410923559786961393 : Int) = (1420506343371123009639452 : Int) * 9 * 37184446232770679360884179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH5)) = N3.frac (1420506343371123009639452) (12394815410923559786961393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12394815410923559786961393 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12394815410923559786961393 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1420506343371123009639452 : Int) * 12394815410923559786961393 = (1420506343371123009639452 : Int) * 12394815410923559786961393 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH5)) = q11EdgeS005G013082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 4 1 q11EdgeS005G013082E2LogH5 q11EdgeS005G013082E2LogH4 q11EdgeS005G013082E2LogH5_exact hBridge32
theorem q11EdgeS005G013082E2LogH3_exact : hsum (q11EdgeS005G013082E2LogY ^ 2) 3 3 = q11EdgeS005G013082E2LogH3 := by
  have hBridge1 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge8 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E2LogH3 = N3.frac (43191290675307188326448445221012504736193473866477) (293296402771657423586936239963955736917797229319039) := by simp only [q11EdgeS005G013082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E2LogH4 = N3.frac (1420506343371123009639452) (12394815410923559786961393) := by simp only [q11EdgeS005G013082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12394815410923559786961393 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41899486110236774798133748566279390988256747045577 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129913893138849099931225 : Int) * (1420506343371123009639452 : Int) * (41899486110236774798133748566279390988256747045577 : Int) = (184543509295773361187813807819016249705246688700 : Int) * 3380404202979152669171289 * 12394815410923559786961393 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH4) = N3.frac (184543509295773361187813807819016249705246688700) (41899486110236774798133748566279390988256747045577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41899486110236774798133748566279390988256747045577 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (293296402771657423586936239963955736917797229319039 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41899486110236774798133748566279390988256747045577 + (184543509295773361187813807819016249705246688700 : Int) * 7) * (293296402771657423586936239963955736917797229319039 : Int) = (43191290675307188326448445221012504736193473866477 : Int) * 7 * 41899486110236774798133748566279390988256747045577 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH4)) = N3.frac (43191290675307188326448445221012504736193473866477) (293296402771657423586936239963955736917797229319039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (293296402771657423586936239963955736917797229319039 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (293296402771657423586936239963955736917797229319039 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43191290675307188326448445221012504736193473866477 : Int) * 293296402771657423586936239963955736917797229319039 = (43191290675307188326448445221012504736193473866477 : Int) * 293296402771657423586936239963955736917797229319039 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH4)) = q11EdgeS005G013082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 3 2 q11EdgeS005G013082E2LogH4 q11EdgeS005G013082E2LogH3 q11EdgeS005G013082E2LogH4_exact hBridge32
theorem q11EdgeS005G013082E2LogH2_exact : hsum (q11EdgeS005G013082E2LogY ^ 2) 2 4 = q11EdgeS005G013082E2LogH2 := by
  have hBridge1 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge8 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E2LogH2 = N3.frac (1019516136254581295037515922718015907091968866494540316731148386255585092896) (4957301963239885784149894946367014514706213638910730195556663294889599356355) := by simp only [q11EdgeS005G013082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E2LogH3 = N3.frac (43191290675307188326448445221012504736193473866477) (293296402771657423586936239963955736917797229319039) := by simp only [q11EdgeS005G013082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (293296402771657423586936239963955736917797229319039 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (991460392647977156829978989273402902941242727782146039111332658977919871271 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129913893138849099931225 : Int) * (43191290675307188326448445221012504736193473866477 : Int) * (991460392647977156829978989273402902941242727782146039111332658977919871271 : Int) = (5611148721320827641507386688922600830145227742478855523963145455533044325 : Int) * 3380404202979152669171289 * 293296402771657423586936239963955736917797229319039 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH3) = N3.frac (5611148721320827641507386688922600830145227742478855523963145455533044325) (991460392647977156829978989273402902941242727782146039111332658977919871271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (991460392647977156829978989273402902941242727782146039111332658977919871271 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4957301963239885784149894946367014514706213638910730195556663294889599356355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 991460392647977156829978989273402902941242727782146039111332658977919871271 + (5611148721320827641507386688922600830145227742478855523963145455533044325 : Int) * 5) * (4957301963239885784149894946367014514706213638910730195556663294889599356355 : Int) = (1019516136254581295037515922718015907091968866494540316731148386255585092896 : Int) * 5 * 991460392647977156829978989273402902941242727782146039111332658977919871271 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH3)) = N3.frac (1019516136254581295037515922718015907091968866494540316731148386255585092896) (4957301963239885784149894946367014514706213638910730195556663294889599356355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4957301963239885784149894946367014514706213638910730195556663294889599356355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4957301963239885784149894946367014514706213638910730195556663294889599356355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1019516136254581295037515922718015907091968866494540316731148386255585092896 : Int) * 4957301963239885784149894946367014514706213638910730195556663294889599356355 = (1019516136254581295037515922718015907091968866494540316731148386255585092896 : Int) * 4957301963239885784149894946367014514706213638910730195556663294889599356355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH3)) = q11EdgeS005G013082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 2 3 q11EdgeS005G013082E2LogH3 q11EdgeS005G013082E2LogH2 q11EdgeS005G013082E2LogH3_exact hBridge32
theorem q11EdgeS005G013082E2LogH1_exact : hsum (q11EdgeS005G013082E2LogY ^ 2) 1 5 = q11EdgeS005G013082E2LogH1 := by
  have hBridge1 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge8 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E2LogH1 = N3.frac (1143668821540602991130507822087970184159287701315523751929918866920730438219223524993327955476928293) (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319) := by simp only [q11EdgeS005G013082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E2LogH2 = N3.frac (1019516136254581295037515922718015907091968866494540316731148386255585092896) (4957301963239885784149894946367014514706213638910730195556663294889599356355) := by simp only [q11EdgeS005G013082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4957301963239885784149894946367014514706213638910730195556663294889599356355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129913893138849099931225 : Int) * (1019516136254581295037515922718015907091968866494540316731148386255585092896 : Int) * (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 : Int) = (26489862075741998601522807198333862253020977876314989224506688063560727505148326797059625767215520 : Int) * 3380404202979152669171289 * 4957301963239885784149894946367014514706213638910730195556663294889599356355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH2) = N3.frac (26489862075741998601522807198333862253020977876314989224506688063560727505148326797059625767215520) (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 + (26489862075741998601522807198333862253020977876314989224506688063560727505148326797059625767215520 : Int) * 3) * (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 : Int) = (1143668821540602991130507822087970184159287701315523751929918866920730438219223524993327955476928293 : Int) * 3 * 3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH2)) = N3.frac (1143668821540602991130507822087970184159287701315523751929918866920730438219223524993327955476928293) (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1143668821540602991130507822087970184159287701315523751929918866920730438219223524993327955476928293 : Int) * 3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 = (1143668821540602991130507822087970184159287701315523751929918866920730438219223524993327955476928293 : Int) * 3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH2)) = q11EdgeS005G013082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 1 4 q11EdgeS005G013082E2LogH2 q11EdgeS005G013082E2LogH1 q11EdgeS005G013082E2LogH2_exact hBridge32
theorem q11EdgeS005G013082E2LogH0_exact : hsum (q11EdgeS005G013082E2LogY ^ 2) 0 6 = q11EdgeS005G013082E2LogH0 := by
  have hBridge1 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge8 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E2LogH0 = N3.frac (11478127819232536970414206669202165119706708526706077133587310873281306385398042315973613540665315957601520109611624941172116) (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191) := by simp only [q11EdgeS005G013082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E2LogH1 = N3.frac (1143668821540602991130507822087970184159287701315523751929918866920730438219223524993327955476928293) (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319) := by simp only [q11EdgeS005G013082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129913893138849099931225 : Int) * (1143668821540602991130507822087970184159287701315523751929918866920730438219223524993327955476928293 : Int) * (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 : Int) = (148578469067859378635526257808723618016934102818172116500356300501938365338638338185937586977362420916870083109660556648925 : Int) * 3380404202979152669171289 * 3351536878394582977586955044668908965718800170317626288116236536571509132142225594588804989129138319 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH1) = N3.frac (148578469067859378635526257808723618016934102818172116500356300501938365338638338185937586977362420916870083109660556648925) (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 + (148578469067859378635526257808723618016934102818172116500356300501938365338638338185937586977362420916870083109660556648925 : Int) * 1) * (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 : Int) = (11478127819232536970414206669202165119706708526706077133587310873281306385398042315973613540665315957601520109611624941172116 : Int) * 1 * 11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH1)) = N3.frac (11478127819232536970414206669202165119706708526706077133587310873281306385398042315973613540665315957601520109611624941172116) (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11478127819232536970414206669202165119706708526706077133587310873281306385398042315973613540665315957601520109611624941172116 : Int) * 11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 = (11478127819232536970414206669202165119706708526706077133587310873281306385398042315973613540665315957601520109611624941172116 : Int) * 11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082E2LogY ^ 2) * q11EdgeS005G013082E2LogH1)) = q11EdgeS005G013082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 0 5 q11EdgeS005G013082E2LogH1 q11EdgeS005G013082E2LogH0 q11EdgeS005G013082E2LogH1_exact hBridge32
theorem q11EdgeS005G013082E2LogP0_exact : (q11EdgeS005G013082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082E2LogP0 := by
  have hBridge1 : q11EdgeS005G013082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082E2LogP1_exact : (q11EdgeS005G013082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082E2LogP1 := by
  have hBridge1 : q11EdgeS005G013082E2LogP1 = N3.frac (129913893138849099931225) (3380404202979152669171289) := by simp only [q11EdgeS005G013082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge10 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (129913893138849099931225 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1 * 3380404202979152669171289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E2LogP0 * (q11EdgeS005G013082E2LogY ^ 2)) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129913893138849099931225 : Int) * 3380404202979152669171289 = (129913893138849099931225 : Int) * 3380404202979152669171289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E2LogP0 * (q11EdgeS005G013082E2LogY ^ 2)) = q11EdgeS005G013082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 0 q11EdgeS005G013082E2LogP0 q11EdgeS005G013082E2LogP1 q11EdgeS005G013082E2LogP0_exact hBridge19
theorem q11EdgeS005G013082E2LogP2_exact : (q11EdgeS005G013082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082E2LogP2 := by
  have hBridge1 : q11EdgeS005G013082E2LogP2 = N3.frac (16877619630492303242502016569561306299730000625) (11427132575519120399491022336258015724070021921521) := by simp only [q11EdgeS005G013082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E2LogP1 = N3.frac (129913893138849099931225) (3380404202979152669171289) := by simp only [q11EdgeS005G013082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge10 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge9.trans hBridge8
  have hInt11 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11427132575519120399491022336258015724070021921521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (129913893138849099931225 : Int) * (129913893138849099931225 : Int) * (11427132575519120399491022336258015724070021921521 : Int) = (16877619630492303242502016569561306299730000625 : Int) * 3380404202979152669171289 * 3380404202979152669171289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E2LogP1 * (q11EdgeS005G013082E2LogY ^ 2)) = N3.frac (16877619630492303242502016569561306299730000625) (11427132575519120399491022336258015724070021921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11427132575519120399491022336258015724070021921521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11427132575519120399491022336258015724070021921521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16877619630492303242502016569561306299730000625 : Int) * 11427132575519120399491022336258015724070021921521 = (16877619630492303242502016569561306299730000625 : Int) * 11427132575519120399491022336258015724070021921521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E2LogP1 * (q11EdgeS005G013082E2LogY ^ 2)) = q11EdgeS005G013082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 1 q11EdgeS005G013082E2LogP1 q11EdgeS005G013082E2LogP2 q11EdgeS005G013082E2LogP1_exact hBridge19
theorem q11EdgeS005G013082E2LogP3_exact : (q11EdgeS005G013082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082E2LogP3 := by
  have hBridge1 : q11EdgeS005G013082E2LogP3 = N3.frac (2192637273113918915445390604963593196928947815056445114016756707015625) (38628326986284824292077103478184528686022443939564131393948025674464410569) := by simp only [q11EdgeS005G013082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E2LogP2 = N3.frac (16877619630492303242502016569561306299730000625) (11427132575519120399491022336258015724070021921521) := by simp only [q11EdgeS005G013082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge10 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge9.trans hBridge8
  have hInt11 : (11427132575519120399491022336258015724070021921521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38628326986284824292077103478184528686022443939564131393948025674464410569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16877619630492303242502016569561306299730000625 : Int) * (129913893138849099931225 : Int) * (38628326986284824292077103478184528686022443939564131393948025674464410569 : Int) = (2192637273113918915445390604963593196928947815056445114016756707015625 : Int) * 11427132575519120399491022336258015724070021921521 * 3380404202979152669171289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E2LogP2 * (q11EdgeS005G013082E2LogY ^ 2)) = N3.frac (2192637273113918915445390604963593196928947815056445114016756707015625) (38628326986284824292077103478184528686022443939564131393948025674464410569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38628326986284824292077103478184528686022443939564131393948025674464410569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38628326986284824292077103478184528686022443939564131393948025674464410569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2192637273113918915445390604963593196928947815056445114016756707015625 : Int) * 38628326986284824292077103478184528686022443939564131393948025674464410569 = (2192637273113918915445390604963593196928947815056445114016756707015625 : Int) * 38628326986284824292077103478184528686022443939564131393948025674464410569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E2LogP2 * (q11EdgeS005G013082E2LogY ^ 2)) = q11EdgeS005G013082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 2 q11EdgeS005G013082E2LogP2 q11EdgeS005G013082E2LogP3 q11EdgeS005G013082E2LogP2_exact hBridge19
theorem q11EdgeS005G013082E2LogP4_exact : (q11EdgeS005G013082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082E2LogP4 := by
  have hBridge1 : q11EdgeS005G013082E2LogP4 = N3.frac (284854044391579150639371732820604326719248964351162845451511198342377296549705774662500390625) (130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441) := by simp only [q11EdgeS005G013082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E2LogP3 = N3.frac (2192637273113918915445390604963593196928947815056445114016756707015625) (38628326986284824292077103478184528686022443939564131393948025674464410569) := by simp only [q11EdgeS005G013082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge10 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge9.trans hBridge8
  have hInt11 : (38628326986284824292077103478184528686022443939564131393948025674464410569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2192637273113918915445390604963593196928947815056445114016756707015625 : Int) * (129913893138849099931225 : Int) * (130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441 : Int) = (284854044391579150639371732820604326719248964351162845451511198342377296549705774662500390625 : Int) * 38628326986284824292077103478184528686022443939564131393948025674464410569 * 3380404202979152669171289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E2LogP3 * (q11EdgeS005G013082E2LogY ^ 2)) = N3.frac (284854044391579150639371732820604326719248964351162845451511198342377296549705774662500390625) (130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (284854044391579150639371732820604326719248964351162845451511198342377296549705774662500390625 : Int) * 130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441 = (284854044391579150639371732820604326719248964351162845451511198342377296549705774662500390625 : Int) * 130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E2LogP3 * (q11EdgeS005G013082E2LogY ^ 2)) = q11EdgeS005G013082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 3 q11EdgeS005G013082E2LogP3 q11EdgeS005G013082E2LogP4 q11EdgeS005G013082E2LogP3_exact hBridge19
theorem q11EdgeS005G013082E2LogP5_exact : (q11EdgeS005G013082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082E2LogP5 := by
  have hBridge1 : q11EdgeS005G013082E2LogP5 = N3.frac (37006497883256591552734196626890912279100132291414393135537860030883580303420642011348940366599421460516223134765625) (441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449) := by simp only [q11EdgeS005G013082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E2LogP4 = N3.frac (284854044391579150639371732820604326719248964351162845451511198342377296549705774662500390625) (130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441) := by simp only [q11EdgeS005G013082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge10 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge9.trans hBridge8
  have hInt11 : (130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (284854044391579150639371732820604326719248964351162845451511198342377296549705774662500390625 : Int) * (129913893138849099931225 : Int) * (441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449 : Int) = (37006497883256591552734196626890912279100132291414393135537860030883580303420642011348940366599421460516223134765625 : Int) * 130579358898490245880011235506580868794238967674712712524009215710578277875671127061901493082953441 * 3380404202979152669171289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E2LogP4 * (q11EdgeS005G013082E2LogY ^ 2)) = N3.frac (37006497883256591552734196626890912279100132291414393135537860030883580303420642011348940366599421460516223134765625) (441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37006497883256591552734196626890912279100132291414393135537860030883580303420642011348940366599421460516223134765625 : Int) * 441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449 = (37006497883256591552734196626890912279100132291414393135537860030883580303420642011348940366599421460516223134765625 : Int) * 441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E2LogP4 * (q11EdgeS005G013082E2LogY ^ 2)) = q11EdgeS005G013082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 4 q11EdgeS005G013082E2LogP4 q11EdgeS005G013082E2LogP5 q11EdgeS005G013082E2LogP4_exact hBridge19
theorem q11EdgeS005G013082E2LogP6_exact : (q11EdgeS005G013082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082E2LogP6 := by
  have hBridge1 : q11EdgeS005G013082E2LogP6 = N3.frac (4807658211448442249223575192270640557326945317910233975018914661074771140313037826537355853780013515008884693694553893042507496093994140625) (1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761) := by simp only [q11EdgeS005G013082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E2LogP5 = N3.frac (37006497883256591552734196626890912279100132291414393135537860030883580303420642011348940366599421460516223134765625) (441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449) := by simp only [q11EdgeS005G013082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge10 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge9.trans hBridge8
  have hInt11 : (441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37006497883256591552734196626890912279100132291414393135537860030883580303420642011348940366599421460516223134765625 : Int) * (129913893138849099931225 : Int) * (1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761 : Int) = (4807658211448442249223575192270640557326945317910233975018914661074771140313037826537355853780013515008884693694553893042507496093994140625 : Int) * 441411013642779646432935600443900318247653548982645650016374853484910442339976778355363998195634553377324027006570040955449 * 3380404202979152669171289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E2LogP5 * (q11EdgeS005G013082E2LogY ^ 2)) = N3.frac (4807658211448442249223575192270640557326945317910233975018914661074771140313037826537355853780013515008884693694553893042507496093994140625) (1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4807658211448442249223575192270640557326945317910233975018914661074771140313037826537355853780013515008884693694553893042507496093994140625 : Int) * 1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761 = (4807658211448442249223575192270640557326945317910233975018914661074771140313037826537355853780013515008884693694553893042507496093994140625 : Int) * 1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E2LogP5 * (q11EdgeS005G013082E2LogY ^ 2)) = q11EdgeS005G013082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2LogY ^ 2) 5 q11EdgeS005G013082E2LogP5 q11EdgeS005G013082E2LogP6 q11EdgeS005G013082E2LogP5_exact hBridge19
def q11EdgeS005G013082E2LogPositive : QI := ⟨((1087497962823 : Rat) / 1099511627776), ((1087497965715 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082E2LogPositive_exact : logPos q11EdgeS005G013082E2LogArgument q11EdgeS005G013082E2LogK = q11EdgeS005G013082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082E2LogArgument q11EdgeS005G013082E2LogK q11EdgeS005G013082E2LogDown q11EdgeS005G013082E2LogUp q11EdgeS005G013082E2LogY q11EdgeS005G013082E2LogH0 q11EdgeS005G013082E2LogP6 q11EdgeS005G013082E2LogPositive
    q11EdgeS005G013082E2LogDown_exact q11EdgeS005G013082E2LogUp_exact q11EdgeS005G013082E2LogY_exact q11EdgeS005G013082E2LogH0_exact q11EdgeS005G013082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E2LogDown = N3.frac (739075928741) (1099511627776) := by simp only [q11EdgeS005G013082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082E2LogUp = N3.frac (369537964371) (549755813888) := by simp only [q11EdgeS005G013082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082E2LogY = N3.frac (-360435699035) (1838587556517) := by simp only [q11EdgeS005G013082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082E2LogH0 = N3.frac (11478127819232536970414206669202165119706708526706077133587310873281306385398042315973613540665315957601520109611624941172116) (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191) := by simp only [q11EdgeS005G013082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082E2LogP6 = N3.frac (4807658211448442249223575192270640557326945317910233975018914661074771140313037826537355853780013515008884693694553893042507496093994140625) (1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761) := by simp only [q11EdgeS005G013082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (739075928741 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1838587556517 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-360435699035 : Int) * 1 < (0 : Int) * 1838587556517 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G013082E2LogY) = N3.frac (360435699035) (1838587556517) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-360435699035) (1838587556517))
  have hInt18 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-360435699035 : Int) * (11478127819232536970414206669202165119706708526706077133587310873281306385398042315973613540665315957601520109611624941172116 : Int) * (20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747 : Int) = (-4137127024138159580147725694308841390656981942002299877627171471817003971218952498878459743144644556157244322686475858033612382710108060 : Int) * 1838587556517 * 11329549350164677591778680411393441501689774423887905017086954572779368020059403977787675953687953536684650026501964384523191 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogH0) = N3.frac (-4137127024138159580147725694308841390656981942002299877627171471817003971218952498878459743144644556157244322686475858033612382710108060) (20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-4137127024138159580147725694308841390656981942002299877627171471817003971218952498878459743144644556157244322686475858033612382710108060 : Int) * (20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747 : Int) = (-8274254048276319160295451388617682781313963884004599755254342943634007942437904997756919486289289112314488645372951716067224765420216120 : Int) * 1 * 20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogH0)) = N3.frac (-8274254048276319160295451388617682781313963884004599755254342943634007942437904997756919486289289112314488645372951716067224765420216120) (20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2743444093979259792431381233995959155828605115787965502593264771928134927031620288744675044583746426315040579892630256072034651568138663293042619385721831360437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (360435699035 : Int) * (4807658211448442249223575192270640557326945317910233975018914661074771140313037826537355853780013515008884693694553893042507496093994140625 : Int) * (2743444093979259792431381233995959155828605115787965502593264771928134927031620288744675044583746426315040579892630256072034651568138663293042619385721831360437 : Int) = (1732851648164777121960727010427952858187359526702195488166349233211495240361373857732388930697748418393974818807508389211256812323866310141365966796875 : Int) * 1838587556517 * 1492147645759340415971901769435497006611119021067722797478376975173987325119625057256630801422691833980578133383532680187871485795593574188598903761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) = N3.frac (1732851648164777121960727010427952858187359526702195488166349233211495240361373857732388930697748418393974818807508389211256812323866310141365966796875) (2743444093979259792431381233995959155828605115787965502593264771928134927031620288744675044583746426315040579892630256072034651568138663293042619385721831360437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1838587556517 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-360435699035 : Int) * (-360435699035 : Int) * (3380404202979152669171289 : Int) = (129913893138849099931225 : Int) * 1838587556517 * 1838587556517 := by decide +kernel
  have hBridge37 : (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) = N3.frac (129913893138849099931225) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G013082E2LogY ^ 2) = (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogY) := pow_two q11EdgeS005G013082E2LogY
  have hBridge39 : (q11EdgeS005G013082E2LogY ^ 2) = N3.frac (129913893138849099931225) (3380404202979152669171289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3380404202979152669171289 - (129913893138849099931225 : Int) * 1) * (3380404202979152669171289 : Int) = (3250490309840303569240064 : Int) * 1 * 3380404202979152669171289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2)) = N3.frac (3250490309840303569240064) (3380404202979152669171289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2743444093979259792431381233995959155828605115787965502593264771928134927031620288744675044583746426315040579892630256072034651568138663293042619385721831360437 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3380404202979152669171289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2638009512356292181401680747111545463176856278845427011919161256298048825641054924499214619301689183174481820257162466436694209177398321857232023924970212032512 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3250490309840303569240064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1732851648164777121960727010427952858187359526702195488166349233211495240361373857732388930697748418393974818807508389211256812323866310141365966796875 : Int) * 3380404202979152669171289 * (2638009512356292181401680747111545463176856278845427011919161256298048825641054924499214619301689183174481820257162466436694209177398321857232023924970212032512 : Int) = (1732851648164777121960727010427952858187359526702195488166349233211495240361373857732388930697748418393974818807508389211256812323866310141365966796875 : Int) * 2743444093979259792431381233995959155828605115787965502593264771928134927031620288744675044583746426315040579892630256072034651568138663293042619385721831360437 * (3250490309840303569240064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) / ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2))) = N3.frac (1732851648164777121960727010427952858187359526702195488166349233211495240361373857732388930697748418393974818807508389211256812323866310141365966796875) (2638009512356292181401680747111545463176856278845427011919161256298048825641054924499214619301689183174481820257162466436694209177398321857232023924970212032512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2638009512356292181401680747111545463176856278845427011919161256298048825641054924499214619301689183174481820257162466436694209177398321857232023924970212032512 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1319004756178146090700840373555772731588428139422713505959580628149024412820527462249607309650844591587240910128581233218347104588699160928616011962485106016256 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1732851648164777121960727010427952858187359526702195488166349233211495240361373857732388930697748418393974818807508389211256812323866310141365966796875 : Int) * (1319004756178146090700840373555772731588428139422713505959580628149024412820527462249607309650844591587240910128581233218347104588699160928616011962485106016256 : Int) = (1732851648164777121960727010427952858187359526702195488166349233211495240361373857732388930697748418393974818807508389211256812323866310141365966796875 : Int) * 1 * 2638009512356292181401680747111545463176856278845427011919161256298048825641054924499214619301689183174481820257162466436694209177398321857232023924970212032512 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) / ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2)))) = N3.frac (1732851648164777121960727010427952858187359526702195488166349233211495240361373857732388930697748418393974818807508389211256812323866310141365966796875) (1319004756178146090700840373555772731588428139422713505959580628149024412820527462249607309650844591587240910128581233218347104588699160928616011962485106016256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G013082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G013082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G013082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G013082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((369537964371 : Int) * 1099511627776 - (739075928741 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G013082E2LogUp - q11EdgeS005G013082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (739075928741 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (739075928741 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (739075928741 : Int) = (1 : Int) * 1099511627776 * (739075928741 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082E2LogUp - q11EdgeS005G013082E2LogDown) / q11EdgeS005G013082E2LogDown) = N3.frac (1) (739075928741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1319004756178146090700840373555772731588428139422713505959580628149024412820527462249607309650844591587240910128581233218347104588699160928616011962485106016256 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-8274254048276319160295451388617682781313963884004599755254342943634007942437904997756919486289289112314488645372951716067224765420216120 : Int) * 1319004756178146090700840373555772731588428139422713505959580628149024412820527462249607309650844591587240910128581233218347104588699160928616011962485106016256 - (1732851648164777121960727010427952858187359526702195488166349233211495240361373857732388930697748418393974818807508389211256812323866310141365966796875 : Int) * 20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747) * (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 : Int) = (-40343074041048195100133371582836671751826097007133739620605356860385851717766795484371296256996071105076895060109924754743594605909754607666713955594936007306895 : Int) * 20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747 * 1319004756178146090700840373555772731588428139422713505959580628149024412820527462249607309650844591587240910128581233218347104588699160928616011962485106016256 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) / ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2))))) = N3.frac (-40343074041048195100133371582836671751826097007133739620605356860385851717766795484371296256996071105076895060109924754743594605909754607666713955594936007306895) (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G013082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-40343074041048195100133371582836671751826097007133739620605356860385851717766795484371296256996071105076895060109924754743594605909754607666713955594936007306895 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712) * (48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000 : Int) = (47900031973847377383439683678443199013793161138029420256586231384287284762786509432963567690792654099706589836938679988379320840525390566891465044253440844791371442299558248229 : Int) * 101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) / ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2))))) + ((q11EdgeS005G013082E2LogK : Rat) * L2.lo)) = N3.frac (47900031973847377383439683678443199013793161138029420256586231384287284762786509432963567690792654099706589836938679988379320840525390566891465044253440844791371442299558248229) (48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1319004756178146090700840373555772731588428139422713505959580628149024412820527462249607309650844591587240910128581233218347104588699160928616011962485106016256 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-8274254048276319160295451388617682781313963884004599755254342943634007942437904997756919486289289112314488645372951716067224765420216120 : Int) * 1319004756178146090700840373555772731588428139422713505959580628149024412820527462249607309650844591587240910128581233218347104588699160928616011962485106016256 + (1732851648164777121960727010427952858187359526702195488166349233211495240361373857732388930697748418393974818807508389211256812323866310141365966796875 : Int) * 20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747) * (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 : Int) = (-40343073774189041282757694800884712145921356846280372508467251682768069803196528468719722166208175777623638627437802658387302667376205509791302193824577120588145 : Int) * 20830368456158039785031468025438519937711181484580984680476088941283397889352511800708033275127332147711259013407545990641053552809685747 * 1319004756178146090700840373555772731588428139422713505959580628149024412820527462249607309650844591587240910128581233218347104588699160928616011962485106016256 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) / ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2))))) = N3.frac (-40343073774189041282757694800884712145921356846280372508467251682768069803196528468719722166208175777623638627437802658387302667376205509791302193824577120588145) (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (739075928741 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-40343073774189041282757694800884712145921356846280372508467251682768069803196528468719722166208175777623638627437802658387302667376205509791302193824577120588145 : Int) * 739075928741 + (1 : Int) * 101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712) * (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 : Int) = (-40343073774051621888787269778393816234753160024482822200776044938500106700405668500920644588276151346169709674897413335563258171172297546269814000500439141536113 : Int) * 101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 * 739075928741 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) / ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2))))) + ((q11EdgeS005G013082E2LogUp - q11EdgeS005G013082E2LogDown) / q11EdgeS005G013082E2LogDown)) = N3.frac (-40343073774051621888787269778393816234753160024482822200776044938500106700405668500920644588276151346169709674897413335563258171172297546269814000500439141536113) (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G013082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-40343073774051621888787269778393816234753160024482822200776044938500106700405668500920644588276151346169709674897413335563258171172297546269814000500439141536113 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712) * (48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000 : Int) = (47900032101161264603607429524664307457549677785453405938355568969429822307646825900337225598418940123844861603076156664502354142306691384053275637477564101738788160707295363291 : Int) * 101563366225717248983964708763794500332308966735548939958887708367474879787180614593219762843115033552217550079900754957812727053329835391503432921111353163251712 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) / ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2))))) + ((q11EdgeS005G013082E2LogUp - q11EdgeS005G013082E2LogDown) / q11EdgeS005G013082E2LogDown)) + ((q11EdgeS005G013082E2LogK : Rat) * L2.hi)) = N3.frac (47900032101161264603607429524664307457549677785453405938355568969429822307646825900337225598418940123844861603076156664502354142306691384053275637477564101738788160707295363291) (48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1087497962823 : Int) * 48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000 ≤ (47900031973847377383439683678443199013793161138029420256586231384287284762786509432963567690792654099706589836938679988379320840525390566891465044253440844791371442299558248229 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (47900031973847377383439683678443199013793161138029420256586231384287284762786509432963567690792654099706589836938679988379320840525390566891465044253440844791371442299558248229 : Int) * 1099511627776 < ((1087497962823 : Int)+1) * 48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) / ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2))))) + ((q11EdgeS005G013082E2LogK : Rat) * L2.lo))) = N3.frac (1087497962823) 1099511627776 := root129_rdn_cert (1087497962823 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1087497965715 : Int)-1) * 48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000 < (47900032101161264603607429524664307457549677785453405938355568969429822307646825900337225598418940123844861603076156664502354142306691384053275637477564101738788160707295363291 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (47900032101161264603607429524664307457549677785453405938355568969429822307646825900337225598418940123844861603076156664502354142306691384053275637477564101738788160707295363291 : Int) * 1099511627776 ≤ (1087497965715 : Int) * 48429186928614258281690935499093294302134021156095952968067030128228607076254184052095300122792736793621802368116738776117671515145223327399937115245510656000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) / ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2))))) + ((q11EdgeS005G013082E2LogUp - q11EdgeS005G013082E2LogDown) / q11EdgeS005G013082E2LogDown)) + ((q11EdgeS005G013082E2LogK : Rat) * L2.hi))) = N3.frac (1087497965715) 1099511627776 := root129_rup_cert (1087497965715 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G013082E2LogPositive.lo = N3.frac (1087497962823) (1099511627776) := by simp only [q11EdgeS005G013082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G013082E2LogPositive.hi = N3.frac (1087497965715) (1099511627776) := by simp only [q11EdgeS005G013082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1087497962823 : Int) * 1099511627776 = (1087497962823 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) / ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2))))) + ((q11EdgeS005G013082E2LogK : Rat) * L2.lo))) = q11EdgeS005G013082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1087497965715 : Int) * 1099511627776 = (1087497965715 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G013082E2LogY * q11EdgeS005G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082E2LogY) * q11EdgeS005G013082E2LogP6) / ((1 : Rat) - (q11EdgeS005G013082E2LogY ^ 2))))) + ((q11EdgeS005G013082E2LogUp - q11EdgeS005G013082E2LogDown) / q11EdgeS005G013082E2LogDown)) + ((q11EdgeS005G013082E2LogK : Rat) * L2.hi))) = q11EdgeS005G013082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G013082E2LogValue : QI := ⟨((1087497962823 : Rat) / 1099511627776), ((1087497965715 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082E2LogValue_exact : logI q11EdgeS005G013082E2LogArgument = q11EdgeS005G013082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082E2LogArgument q11EdgeS005G013082E2LogK q11EdgeS005G013082E2LogPositive q11EdgeS005G013082E2LogValue q11EdgeS005G013082E2LogK_exact q11EdgeS005G013082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E2LogArgument = N3.frac (122079014744023516957086416477763466821761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (122079014744023516957086416477763466821761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082E2LogPositive.lo = N3.frac (1087497962823) (1099511627776) := by simp only [q11EdgeS005G013082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082E2LogPositive.hi = N3.frac (1087497965715) (1099511627776) := by simp only [q11EdgeS005G013082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082E2LogValue.lo = N3.frac (1087497962823) (1099511627776) := by simp only [q11EdgeS005G013082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082E2LogValue.hi = N3.frac (1087497965715) (1099511627776) := by simp only [q11EdgeS005G013082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1087497962823 : Int) * 1099511627776 = (1087497962823 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082E2LogPositive.lo = q11EdgeS005G013082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1087497965715 : Int) * 1099511627776 = (1087497965715 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082E2LogPositive.hi = q11EdgeS005G013082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082E2AtanMagnitude : Rat := ((258433625754247440319 : Rat) / 235140544831250000000)
def q11EdgeS005G013082E2AtanReduced : Rat := ((235140544831250000000 : Rat) / 258433625754247440319)
def q11EdgeS005G013082E2AtanRatio : Rat := ((165261302062257679043 : Rat) / 1739156137510739761276)
def q11EdgeS005G013082E2AtanDown : Rat := ((104479821747 : Rat) / 1099511627776)
def q11EdgeS005G013082E2AtanUp : Rat := ((26119955437 : Rat) / 274877906944)
def q11EdgeS005G013082E2AtanIndex : Nat := 3
theorem q11EdgeS005G013082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082E2AtanArgument = q11EdgeS005G013082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082E2AtanArgument = N3.frac (-258433625754247440319) (235140544831250000000) := by simp only [q11EdgeS005G013082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-258433625754247440319 : Int) * 1 < (0 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G013082E2AtanArgument) = N3.frac (258433625754247440319) (235140544831250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-258433625754247440319) (235140544831250000000))
  have hBridge8 : q11EdgeS005G013082E2AtanMagnitude = N3.frac (258433625754247440319) (235140544831250000000) := by simp only [q11EdgeS005G013082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (258433625754247440319 : Int) * 235140544831250000000 = (258433625754247440319 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G013082E2AtanArgument) = q11EdgeS005G013082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G013082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082E2AtanMagnitude = q11EdgeS005G013082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G013082E2AtanMagnitude = N3.frac (258433625754247440319) (235140544831250000000) := by simp only [q11EdgeS005G013082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 235140544831250000000 < (258433625754247440319 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G013082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (258433625754247440319 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (258433625754247440319 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 235140544831250000000 * (258433625754247440319 : Int) = (235140544831250000000 : Int) * 1 * (258433625754247440319 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G013082E2AtanMagnitude) = N3.frac (235140544831250000000) (258433625754247440319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G013082E2AtanReduced = N3.frac (235140544831250000000) (258433625754247440319) := by simp only [q11EdgeS005G013082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (258433625754247440319 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (258433625754247440319 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (235140544831250000000 : Int) * 258433625754247440319 = (235140544831250000000 : Int) * 258433625754247440319 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G013082E2AtanMagnitude) = q11EdgeS005G013082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G013082E2AtanIndex_exact : atIdx q11EdgeS005G013082E2AtanReduced = q11EdgeS005G013082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G013082E2AtanReduced = N3.frac (235140544831250000000) (258433625754247440319) := by simp only [q11EdgeS005G013082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (258433625754247440319 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 258433625754247440319 ≤ (235140544831250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (258433625754247440319 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 258433625754247440319 ≤ (235140544831250000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (258433625754247440319 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 258433625754247440319 ≤ (235140544831250000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G013082E2AtanIndex]
theorem q11EdgeS005G013082E2AtanRatio_exact : (q11EdgeS005G013082E2AtanReduced - (q11EdgeS005G013082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082E2AtanReduced * ((q11EdgeS005G013082E2AtanIndex : Rat) / 4)) = q11EdgeS005G013082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G013082E2AtanReduced = N3.frac (235140544831250000000) (258433625754247440319) := by simp only [q11EdgeS005G013082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G013082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G013082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G013082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (258433625754247440319 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1033734503016989761276 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((235140544831250000000 : Int) * 4 - (3 : Int) * 258433625754247440319) * (1033734503016989761276 : Int) = (165261302062257679043 : Int) * 258433625754247440319 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082E2AtanReduced - ((q11EdgeS005G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (165261302062257679043) (1033734503016989761276) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (258433625754247440319 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (258433625754247440319 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (235140544831250000000 : Int) * (3 : Int) * (258433625754247440319 : Int) = (176355408623437500000 : Int) * 258433625754247440319 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082E2AtanReduced * ((q11EdgeS005G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (176355408623437500000) (258433625754247440319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (258433625754247440319 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (258433625754247440319 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 258433625754247440319 + (176355408623437500000 : Int) * 1) * (258433625754247440319 : Int) = (434789034377684940319 : Int) * 1 * 258433625754247440319 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082E2AtanReduced * ((q11EdgeS005G013082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (434789034377684940319) (258433625754247440319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1033734503016989761276 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (258433625754247440319 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1739156137510739761276 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (434789034377684940319 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (165261302062257679043 : Int) * 258433625754247440319 * (1739156137510739761276 : Int) = (165261302062257679043 : Int) * 1033734503016989761276 * (434789034377684940319 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082E2AtanReduced - ((q11EdgeS005G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082E2AtanReduced * ((q11EdgeS005G013082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (165261302062257679043) (1739156137510739761276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082E2AtanRatio = N3.frac (165261302062257679043) (1739156137510739761276) := by simp only [q11EdgeS005G013082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1739156137510739761276 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1739156137510739761276 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (165261302062257679043 : Int) * 1739156137510739761276 = (165261302062257679043 : Int) * 1739156137510739761276 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082E2AtanReduced - ((q11EdgeS005G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082E2AtanReduced * ((q11EdgeS005G013082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082E2AtanDown_exact : rdn q11EdgeS005G013082E2AtanRatio = q11EdgeS005G013082E2AtanDown := by
  have hBridge1 : q11EdgeS005G013082E2AtanRatio = N3.frac (165261302062257679043) (1739156137510739761276) := by simp only [q11EdgeS005G013082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1739156137510739761276 : Nat) := by decide +kernel
  have hInt3 : (104479821747 : Int) * 1739156137510739761276 ≤ (165261302062257679043 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (165261302062257679043 : Int) * 1099511627776 < ((104479821747 : Int)+1) * 1739156137510739761276 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082E2AtanRatio) = N3.frac (104479821747) 1099511627776 := root129_rdn_cert (104479821747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (104479821747 : Int) * 1099511627776 = (104479821747 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082E2AtanRatio) = q11EdgeS005G013082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082E2AtanUp_exact : rup q11EdgeS005G013082E2AtanRatio = q11EdgeS005G013082E2AtanUp := by
  have hBridge1 : q11EdgeS005G013082E2AtanRatio = N3.frac (165261302062257679043) (1739156137510739761276) := by simp only [q11EdgeS005G013082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1739156137510739761276 : Nat) := by decide +kernel
  have hInt3 : ((104479821748 : Int)-1) * 1739156137510739761276 < (165261302062257679043 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (165261302062257679043 : Int) * 1099511627776 ≤ (104479821748 : Int) * 1739156137510739761276 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082E2AtanRatio) = N3.frac (104479821748) 1099511627776 := root129_rup_cert (104479821748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082E2AtanUp = N3.frac (26119955437) (274877906944) := by simp only [q11EdgeS005G013082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (104479821748 : Int) * 274877906944 = (26119955437 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082E2AtanRatio) = q11EdgeS005G013082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082E2AtanH0 : Rat := ((141598575106474936435567281721547055587676112854834915622067534029622377070930962449545776856828958683728800118021371879571 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G013082E2AtanH1 : Rat := ((116846893658263139743357515591767377489294198995950249230536742765202389385216418225205354719774703 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G013082E2AtanH2 : Rat := ((19310840258686985012040663405114133479279737823762532433819292390721434851 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G013082E2AtanH3 : Rat := ((15964447248757446919845569495862408556541094133751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G013082E2AtanH4 : Rat := ((13199939717390356874579855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G013082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082E2AtanP1 : Rat := ((10916033152284894132009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G013082E2AtanP2 : Rat := ((119159779781782882683722181391189161518376081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G013082E2AtanP3 : Rat := ((1300752106516909195072952684616651275178418845650943570099722076729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G013082E2AtanP4 : Rat := ((14199053117642992664334999721214545445587282026017469674930575448555451686429843352918561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G013082E2AtanP5 : Rat := ((154997334563245090937674250749735609825416057613566498354748558872978406799153569803736213298237843692960319049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G013082E2AtanP6 : Rat := ((1691956042608176684471011172257893749673713961150284100758096488773233662843263392006375198091636785906150905287522857647144563339441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G013082E2AtanH6_exact : hsum (-q11EdgeS005G013082E2AtanDown ^ 2) 6 0 = q11EdgeS005G013082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge8 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (-10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082E2AtanH5_exact : hsum (-q11EdgeS005G013082E2AtanDown ^ 2) 5 1 = q11EdgeS005G013082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge8 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (-10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10916033152284894132009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH6)) = q11EdgeS005G013082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E2AtanDown ^ 2) 5 0 q11EdgeS005G013082E2AtanH6 q11EdgeS005G013082E2AtanH5 q11EdgeS005G013082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1f8428bd68d3b4e4 : q11EdgeS005G013082E2AtanH4 = N3.frac (13199939717390356874579855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanH4_exact : hsum (-q11EdgeS005G013082E2AtanDown ^ 2) 4 2 = q11EdgeS005G013082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge8 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (-10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E2AtanH4 = N3.frac (13199939717390356874579855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f8428bd68d3b4e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10916033152284894132009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10916033152284894132009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH5) = N3.frac (-10916033152284894132009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10916033152284894132009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13199939717390356874579855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH5)) = N3.frac (13199939717390356874579855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13199939717390356874579855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13199939717390356874579855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH5)) = q11EdgeS005G013082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E2AtanDown ^ 2) 4 1 q11EdgeS005G013082E2AtanH5 q11EdgeS005G013082E2AtanH4 q11EdgeS005G013082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fa9d26bd69e432ed : q11EdgeS005G013082E2AtanH3 = N3.frac (15964447248757446919845569495862408556541094133751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanH3_exact : hsum (-q11EdgeS005G013082E2AtanDown ^ 2) 3 3 = q11EdgeS005G013082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge8 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (-10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E2AtanH3 = N3.frac (15964447248757446919845569495862408556541094133751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa9d26bd69e432ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E2AtanH4 = N3.frac (13199939717390356874579855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f8428bd68d3b4e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10916033152284894132009 : Int) * (13199939717390356874579855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16010108840355025770709094859529237096309119855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH4) = N3.frac (-16010108840355025770709094859529237096309119855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16010108840355025770709094859529237096309119855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15964447248757446919845569495862408556541094133751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH4)) = N3.frac (15964447248757446919845569495862408556541094133751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15964447248757446919845569495862408556541094133751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15964447248757446919845569495862408556541094133751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH4)) = q11EdgeS005G013082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E2AtanDown ^ 2) 3 2 q11EdgeS005G013082E2AtanH4 q11EdgeS005G013082E2AtanH3 q11EdgeS005G013082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3aa0760288478c2d : q11EdgeS005G013082E2AtanH2 = N3.frac (19310840258686985012040663405114133479279737823762532433819292390721434851) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanH2_exact : hsum (-q11EdgeS005G013082E2AtanDown ^ 2) 2 4 = q11EdgeS005G013082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge8 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (-10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E2AtanH2 = N3.frac (19310840258686985012040663405114133479279737823762532433819292390721434851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3aa0760288478c2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E2AtanH3 = N3.frac (15964447248757446919845569495862408556541094133751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa9d26bd69e432ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10916033152284894132009 : Int) * (15964447248757446919845569495862408556541094133751 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-24895490775048522675121820611594038964517008373855221103675164699476537 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH3) = N3.frac (-24895490775048522675121820611594038964517008373855221103675164699476537) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-24895490775048522675121820611594038964517008373855221103675164699476537 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19310840258686985012040663405114133479279737823762532433819292390721434851 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH3)) = N3.frac (19310840258686985012040663405114133479279737823762532433819292390721434851) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19310840258686985012040663405114133479279737823762532433819292390721434851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19310840258686985012040663405114133479279737823762532433819292390721434851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH3)) = q11EdgeS005G013082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E2AtanDown ^ 2) 2 3 q11EdgeS005G013082E2AtanH3 q11EdgeS005G013082E2AtanH2 q11EdgeS005G013082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_40870de9e5765381 : q11EdgeS005G013082E2AtanH1 = N3.frac (116846893658263139743357515591767377489294198995950249230536742765202389385216418225205354719774703) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanH1_exact : hsum (-q11EdgeS005G013082E2AtanDown ^ 2) 1 5 = q11EdgeS005G013082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge8 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (-10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E2AtanH1 = N3.frac (116846893658263139743357515591767377489294198995950249230536742765202389385216418225205354719774703) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40870de9e5765381
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E2AtanH2 = N3.frac (19310840258686985012040663405114133479279737823762532433819292390721434851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3aa0760288478c2d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-10916033152284894132009 : Int) * (19310840258686985012040663405114133479279737823762532433819292390721434851 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-210797772462304929456226082519329604618183244555217705516848555006565177572937342019186687245659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH2) = N3.frac (-210797772462304929456226082519329604618183244555217705516848555006565177572937342019186687245659) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-210797772462304929456226082519329604618183244555217705516848555006565177572937342019186687245659 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116846893658263139743357515591767377489294198995950249230536742765202389385216418225205354719774703 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH2)) = N3.frac (116846893658263139743357515591767377489294198995950249230536742765202389385216418225205354719774703) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116846893658263139743357515591767377489294198995950249230536742765202389385216418225205354719774703 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116846893658263139743357515591767377489294198995950249230536742765202389385216418225205354719774703 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH2)) = q11EdgeS005G013082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E2AtanDown ^ 2) 1 4 q11EdgeS005G013082E2AtanH2 q11EdgeS005G013082E2AtanH1 q11EdgeS005G013082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6bb4d79fda31457f : q11EdgeS005G013082E2AtanH0 = N3.frac (141598575106474936435567281721547055587676112854834915622067534029622377070930962449545776856828958683728800118021371879571) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanH0_exact : hsum (-q11EdgeS005G013082E2AtanDown ^ 2) 0 6 = q11EdgeS005G013082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge8 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (-10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E2AtanH0 = N3.frac (141598575106474936435567281721547055587676112854834915622067534029622377070930962449545776856828958683728800118021371879571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6bb4d79fda31457f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E2AtanH1 = N3.frac (116846893658263139743357515591767377489294198995950249230536742765202389385216418225205354719774703) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40870de9e5765381
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-10916033152284894132009 : Int) * (116846893658263139743357515591767377489294198995950249230536742765202389385216418225205354719774703 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-425168188305035995508272738618597500457705750772377583618730580113242139995303255084717573578622045245874340479740256109 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH1) = N3.frac (-425168188305035995508272738618597500457705750772377583618730580113242139995303255084717573578622045245874340479740256109) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-425168188305035995508272738618597500457705750772377583618730580113242139995303255084717573578622045245874340479740256109 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141598575106474936435567281721547055587676112854834915622067534029622377070930962449545776856828958683728800118021371879571 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH1)) = N3.frac (141598575106474936435567281721547055587676112854834915622067534029622377070930962449545776856828958683728800118021371879571) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141598575106474936435567281721547055587676112854834915622067534029622377070930962449545776856828958683728800118021371879571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141598575106474936435567281721547055587676112854834915622067534029622377070930962449545776856828958683728800118021371879571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082E2AtanDown ^ 2)) * q11EdgeS005G013082E2AtanH1)) = q11EdgeS005G013082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E2AtanDown ^ 2) 0 5 q11EdgeS005G013082E2AtanH1 q11EdgeS005G013082E2AtanH0 q11EdgeS005G013082E2AtanH1_exact hBridge33
theorem q11EdgeS005G013082E2AtanP0_exact : (q11EdgeS005G013082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G013082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e95f6f15ce02042b : q11EdgeS005G013082E2AtanP1 = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanP1_exact : (q11EdgeS005G013082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G013082E2AtanP1 = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e95f6f15ce02042b
  have hBridge2 : q11EdgeS005G013082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge10 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10916033152284894132009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E2AtanP0 * (q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10916033152284894132009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10916033152284894132009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E2AtanP0 * (q11EdgeS005G013082E2AtanDown ^ 2)) = q11EdgeS005G013082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2AtanDown ^ 2) 0 q11EdgeS005G013082E2AtanP0 q11EdgeS005G013082E2AtanP1 q11EdgeS005G013082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b0b61b69fe3d42c0 : q11EdgeS005G013082E2AtanP2 = N3.frac (119159779781782882683722181391189161518376081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanP2_exact : (q11EdgeS005G013082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G013082E2AtanP2 = N3.frac (119159779781782882683722181391189161518376081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0b61b69fe3d42c0
  have hBridge2 : q11EdgeS005G013082E2AtanP1 = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e95f6f15ce02042b
  have hBridge3 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge10 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10916033152284894132009 : Int) * (10916033152284894132009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (119159779781782882683722181391189161518376081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E2AtanP1 * (q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (119159779781782882683722181391189161518376081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119159779781782882683722181391189161518376081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (119159779781782882683722181391189161518376081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E2AtanP1 * (q11EdgeS005G013082E2AtanDown ^ 2)) = q11EdgeS005G013082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2AtanDown ^ 2) 1 q11EdgeS005G013082E2AtanP1 q11EdgeS005G013082E2AtanP2 q11EdgeS005G013082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_24aa64bda966ee9f : q11EdgeS005G013082E2AtanP3 = N3.frac (1300752106516909195072952684616651275178418845650943570099722076729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanP3_exact : (q11EdgeS005G013082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G013082E2AtanP3 = N3.frac (1300752106516909195072952684616651275178418845650943570099722076729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24aa64bda966ee9f
  have hBridge2 : q11EdgeS005G013082E2AtanP2 = N3.frac (119159779781782882683722181391189161518376081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0b61b69fe3d42c0
  have hBridge3 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge10 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119159779781782882683722181391189161518376081 : Int) * (10916033152284894132009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1300752106516909195072952684616651275178418845650943570099722076729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E2AtanP2 * (q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (1300752106516909195072952684616651275178418845650943570099722076729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1300752106516909195072952684616651275178418845650943570099722076729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1300752106516909195072952684616651275178418845650943570099722076729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E2AtanP2 * (q11EdgeS005G013082E2AtanDown ^ 2)) = q11EdgeS005G013082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2AtanDown ^ 2) 2 q11EdgeS005G013082E2AtanP2 q11EdgeS005G013082E2AtanP3 q11EdgeS005G013082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4cd3a047fcd34c4f : q11EdgeS005G013082E2AtanP4 = N3.frac (14199053117642992664334999721214545445587282026017469674930575448555451686429843352918561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanP4_exact : (q11EdgeS005G013082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G013082E2AtanP4 = N3.frac (14199053117642992664334999721214545445587282026017469674930575448555451686429843352918561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4cd3a047fcd34c4f
  have hBridge2 : q11EdgeS005G013082E2AtanP3 = N3.frac (1300752106516909195072952684616651275178418845650943570099722076729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24aa64bda966ee9f
  have hBridge3 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge10 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1300752106516909195072952684616651275178418845650943570099722076729 : Int) * (10916033152284894132009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14199053117642992664334999721214545445587282026017469674930575448555451686429843352918561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E2AtanP3 * (q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (14199053117642992664334999721214545445587282026017469674930575448555451686429843352918561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14199053117642992664334999721214545445587282026017469674930575448555451686429843352918561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14199053117642992664334999721214545445587282026017469674930575448555451686429843352918561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E2AtanP3 * (q11EdgeS005G013082E2AtanDown ^ 2)) = q11EdgeS005G013082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2AtanDown ^ 2) 3 q11EdgeS005G013082E2AtanP3 q11EdgeS005G013082E2AtanP4 q11EdgeS005G013082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_155f7f56db414c10 : q11EdgeS005G013082E2AtanP5 = N3.frac (154997334563245090937674250749735609825416057613566498354748558872978406799153569803736213298237843692960319049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanP5_exact : (q11EdgeS005G013082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G013082E2AtanP5 = N3.frac (154997334563245090937674250749735609825416057613566498354748558872978406799153569803736213298237843692960319049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_155f7f56db414c10
  have hBridge2 : q11EdgeS005G013082E2AtanP4 = N3.frac (14199053117642992664334999721214545445587282026017469674930575448555451686429843352918561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4cd3a047fcd34c4f
  have hBridge3 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge10 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14199053117642992664334999721214545445587282026017469674930575448555451686429843352918561 : Int) * (10916033152284894132009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (154997334563245090937674250749735609825416057613566498354748558872978406799153569803736213298237843692960319049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E2AtanP4 * (q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (154997334563245090937674250749735609825416057613566498354748558872978406799153569803736213298237843692960319049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154997334563245090937674250749735609825416057613566498354748558872978406799153569803736213298237843692960319049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (154997334563245090937674250749735609825416057613566498354748558872978406799153569803736213298237843692960319049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E2AtanP4 * (q11EdgeS005G013082E2AtanDown ^ 2)) = q11EdgeS005G013082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2AtanDown ^ 2) 4 q11EdgeS005G013082E2AtanP4 q11EdgeS005G013082E2AtanP5 q11EdgeS005G013082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d72d2b3dd54f9cf1 : q11EdgeS005G013082E2AtanP6 = N3.frac (1691956042608176684471011172257893749673713961150284100758096488773233662843263392006375198091636785906150905287522857647144563339441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanP6_exact : (q11EdgeS005G013082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G013082E2AtanP6 = N3.frac (1691956042608176684471011172257893749673713961150284100758096488773233662843263392006375198091636785906150905287522857647144563339441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d72d2b3dd54f9cf1
  have hBridge2 : q11EdgeS005G013082E2AtanP5 = N3.frac (154997334563245090937674250749735609825416057613566498354748558872978406799153569803736213298237843692960319049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_155f7f56db414c10
  have hBridge3 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104479821747 : Int) * (104479821747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10916033152284894132009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E2AtanDown ^ 2) = (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanDown) := pow_two q11EdgeS005G013082E2AtanDown
  have hBridge10 : (q11EdgeS005G013082E2AtanDown ^ 2) = N3.frac (10916033152284894132009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154997334563245090937674250749735609825416057613566498354748558872978406799153569803736213298237843692960319049 : Int) * (10916033152284894132009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1691956042608176684471011172257893749673713961150284100758096488773233662843263392006375198091636785906150905287522857647144563339441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E2AtanP5 * (q11EdgeS005G013082E2AtanDown ^ 2)) = N3.frac (1691956042608176684471011172257893749673713961150284100758096488773233662843263392006375198091636785906150905287522857647144563339441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1691956042608176684471011172257893749673713961150284100758096488773233662843263392006375198091636785906150905287522857647144563339441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1691956042608176684471011172257893749673713961150284100758096488773233662843263392006375198091636785906150905287522857647144563339441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E2AtanP5 * (q11EdgeS005G013082E2AtanDown ^ 2)) = q11EdgeS005G013082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E2AtanDown ^ 2) 5 q11EdgeS005G013082E2AtanP5 q11EdgeS005G013082E2AtanP6 q11EdgeS005G013082E2AtanP5_exact hBridge19
def q11EdgeS005G013082E2AtanSeries : QI := ⟨((232506078611049057481192218115667226184377327964703588964515722033241343358461357723398243647628418651601494582456322708509380373988602454967546761889698566171 : Rat) / (715 * 2 ^ 520)), ((232506078613300552973899053363170471601808740400866589894669145572357458136552044461032226912218063148484155104691522655591271646833365546756374830024504618981 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G013082E2AtanShifted : QI := ⟨((172783287285139374432186182510981085703234125372360486073084846457782827077156546885862256611961302861858403713761406086542743796453859463764972072299284403307276998456108843 : Rat) / (68187713623046875 * 2 ^ 520)), ((172783287285354093774910124353155609856994791453963974900344601273734875041438507127589400371941915286281285373628852027560493077780841723375825189178242604999190146870155477 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G013082E2AtanPositive : QI := ⟨((194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843 : Rat) / (68187713623046875 * 2 ^ 520)), ((194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G013082E2AtanValue : QI := ⟨((-457702413985 : Rat) / 549755813888), ((-14303200437 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_2149e7c63cd0c820 : q11EdgeS005G013082E2AtanSeries.lo = N3.frac (232506078611049057481192218115667226184377327964703588964515722033241343358461357723398243647628418651601494582456322708509380373988602454967546761889698566171) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b54055300c2fb861 : q11EdgeS005G013082E2AtanSeries.hi = N3.frac (232506078613300552973899053363170471601808740400866589894669145572357458136552044461032226912218063148484155104691522655591271646833365546756374830024504618981) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanSeries_exact : atser q11EdgeS005G013082E2AtanRatio = q11EdgeS005G013082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082E2AtanRatio q11EdgeS005G013082E2AtanDown q11EdgeS005G013082E2AtanUp q11EdgeS005G013082E2AtanH0 q11EdgeS005G013082E2AtanP6 q11EdgeS005G013082E2AtanSeries
    q11EdgeS005G013082E2AtanDown_exact q11EdgeS005G013082E2AtanUp_exact q11EdgeS005G013082E2AtanH0_exact q11EdgeS005G013082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E2AtanDown = N3.frac (104479821747) (1099511627776) := by simp only [q11EdgeS005G013082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082E2AtanUp = N3.frac (26119955437) (274877906944) := by simp only [q11EdgeS005G013082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082E2AtanH0 = N3.frac (141598575106474936435567281721547055587676112854834915622067534029622377070930962449545776856828958683728800118021371879571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6bb4d79fda31457f
  have hBridge7 : q11EdgeS005G013082E2AtanP6 = N3.frac (1691956042608176684471011172257893749673713961150284100758096488773233662843263392006375198091636785906150905287522857647144563339441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d72d2b3dd54f9cf1
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (104479821747 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G013082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (104479821747 : Int) * (141598575106474936435567281721547055587676112854834915622067534029622377070930962449545776856828958683728800118021371879571 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (14794193886753692904311225145092567656873100601043007271305401575010802574093286932071693247118127542943612785621065496313976430830537 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanH0) = N3.frac (14794193886753692904311225145092567656873100601043007271305401575010802574093286932071693247118127542943612785621065496313976430830537) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (104479821747 : Int) * (1691956042608176684471011172257893749673713961150284100758096488773233662843263392006375198091636785906150905287522857647144563339441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (176775265735461836958212710266350250479575074072446965925614108714054039798644056396596665384216025962942648455323067950161719801244946734623427 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanP6) = N3.frac (176775265735461836958212710266350250479575074072446965925614108714054039798644056396596665384216025962942648455323067950161719801244946734623427) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (176775265735461836958212710266350250479575074072446965925614108714054039798644056396596665384216025962942648455323067950161719801244946734623427 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (176775265735461836958212710266350250479575074072446965925614108714054039798644056396596665384216025962942648455323067950161719801244946734623427 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanP6) / (13 : Rat)) = N3.frac (176775265735461836958212710266350250479575074072446965925614108714054039798644056396596665384216025962942648455323067950161719801244946734623427) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((14794193886753692904311225145092567656873100601043007271305401575010802574093286932071693247118127542943612785621065496313976430830537 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (176775265735461836958212710266350250479575074072446965925614108714054039798644056396596665384216025962942648455323067950161719801244946734623427 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (232506078611049057481192218115667226184377327964703588964515722033241343358461357723398243647628418651601494582456322708509380373988602454967546761889698566171 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanH0) - ((q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanP6) / (13 : Rat))) = N3.frac (232506078611049057481192218115667226184377327964703588964515722033241343358461357723398243647628418651601494582456322708509380373988602454967546761889698566171) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((14794193886753692904311225145092567656873100601043007271305401575010802574093286932071693247118127542943612785621065496313976430830537 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (176775265735461836958212710266350250479575074072446965925614108714054039798644056396596665384216025962942648455323067950161719801244946734623427 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (232506078611068502760423118917732629582506626492256342222663691199493160910419903667776094493832044284793758345312246399839465911463120244145683706030507143141 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanH0) + ((q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanP6) / (13 : Rat))) = N3.frac (232506078611068502760423118917732629582506626492256342222663691199493160910419903667776094493832044284793758345312246399839465911463120244145683706030507143141) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((26119955437 : Int) * 1099511627776 - (104479821747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G013082E2AtanUp - q11EdgeS005G013082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((232506078611068502760423118917732629582506626492256342222663691199493160910419903667776094493832044284793758345312246399839465911463120244145683706030507143141 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (232506078613300552973899053363170471601808740400866589894669145572357458136552044461032226912218063148484155104691522655591271646833365546756374830024504618981 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanH0) + ((q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G013082E2AtanUp - q11EdgeS005G013082E2AtanDown)) = N3.frac (232506078613300552973899053363170471601808740400866589894669145572357458136552044461032226912218063148484155104691522655591271646833365546756374830024504618981) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G013082E2AtanSeries.lo = N3.frac (232506078611049057481192218115667226184377327964703588964515722033241343358461357723398243647628418651601494582456322708509380373988602454967546761889698566171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2149e7c63cd0c820
  have hBridge52 : q11EdgeS005G013082E2AtanSeries.hi = N3.frac (232506078613300552973899053363170471601808740400866589894669145572357458136552044461032226912218063148484155104691522655591271646833365546756374830024504618981) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b54055300c2fb861
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (232506078611049057481192218115667226184377327964703588964515722033241343358461357723398243647628418651601494582456322708509380373988602454967546761889698566171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (232506078611049057481192218115667226184377327964703588964515722033241343358461357723398243647628418651601494582456322708509380373988602454967546761889698566171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanH0) - ((q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanP6) / (13 : Rat))) = q11EdgeS005G013082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (232506078613300552973899053363170471601808740400866589894669145572357458136552044461032226912218063148484155104691522655591271646833365546756374830024504618981 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (232506078613300552973899053363170471601808740400866589894669145572357458136552044461032226912218063148484155104691522655591271646833365546756374830024504618981 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanH0) + ((q11EdgeS005G013082E2AtanDown * q11EdgeS005G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G013082E2AtanUp - q11EdgeS005G013082E2AtanDown)) = q11EdgeS005G013082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9973d8d4858ab24d : q11EdgeS005G013082E2AtanShifted.lo = N3.frac (172783287285139374432186182510981085703234125372360486073084846457782827077156546885862256611961302861858403713761406086542743796453859463764972072299284403307276998456108843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b970d4f6d8d2e318 : q11EdgeS005G013082E2AtanShifted.hi = N3.frac (172783287285354093774910124353155609856994791453963974900344601273734875041438507127589400371941915286281285373628852027560493077780841723375825189178242604999190146870155477) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanShifted_exact : atanS q11EdgeS005G013082E2AtanReduced = q11EdgeS005G013082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082E2AtanReduced q11EdgeS005G013082E2AtanRatio q11EdgeS005G013082E2AtanIndex q11EdgeS005G013082E2AtanSeries q11EdgeS005G013082E2AtanShifted
    q11EdgeS005G013082E2AtanIndex_exact q11EdgeS005G013082E2AtanRatio_exact q11EdgeS005G013082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082E2AtanSeries.lo = N3.frac (232506078611049057481192218115667226184377327964703588964515722033241343358461357723398243647628418651601494582456322708509380373988602454967546761889698566171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2149e7c63cd0c820
  have hBridge9 : q11EdgeS005G013082E2AtanSeries.hi = N3.frac (232506078613300552973899053363170471601808740400866589894669145572357458136552044461032226912218063148484155104691522655591271646833365546756374830024504618981) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b54055300c2fb861
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (232506078611049057481192218115667226184377327964703588964515722033241343358461357723398243647628418651601494582456322708509380373988602454967546761889698566171 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (172783287285139374432186182510981085703234125372360486073084846457782827077156546885862256611961302861858403713761406086542743796453859463764972072299284403307276998456108843 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G013082E2AtanSeries.lo) = N3.frac (172783287285139374432186182510981085703234125372360486073084846457782827077156546885862256611961302861858403713761406086542743796453859463764972072299284403307276998456108843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (232506078613300552973899053363170471601808740400866589894669145572357458136552044461032226912218063148484155104691522655591271646833365546756374830024504618981 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (172783287285354093774910124353155609856994791453963974900344601273734875041438507127589400371941915286281285373628852027560493077780841723375825189178242604999190146870155477 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G013082E2AtanSeries.hi) = N3.frac (172783287285354093774910124353155609856994791453963974900344601273734875041438507127589400371941915286281285373628852027560493077780841723375825189178242604999190146870155477) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082E2AtanShifted.lo = N3.frac (172783287285139374432186182510981085703234125372360486073084846457782827077156546885862256611961302861858403713761406086542743796453859463764972072299284403307276998456108843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9973d8d4858ab24d
  have hBridge21 : q11EdgeS005G013082E2AtanShifted.hi = N3.frac (172783287285354093774910124353155609856994791453963974900344601273734875041438507127589400371941915286281285373628852027560493077780841723375825189178242604999190146870155477) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b970d4f6d8d2e318
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (172783287285139374432186182510981085703234125372360486073084846457782827077156546885862256611961302861858403713761406086542743796453859463764972072299284403307276998456108843 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (172783287285139374432186182510981085703234125372360486073084846457782827077156546885862256611961302861858403713761406086542743796453859463764972072299284403307276998456108843 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G013082E2AtanSeries.lo) = q11EdgeS005G013082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (172783287285354093774910124353155609856994791453963974900344601273734875041438507127589400371941915286281285373628852027560493077780841723375825189178242604999190146870155477 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (172783287285354093774910124353155609856994791453963974900344601273734875041438507127589400371941915286281285373628852027560493077780841723375825189178242604999190146870155477 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G013082E2AtanSeries.hi) = q11EdgeS005G013082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c7cace4db3e56497 : q11EdgeS005G013082E2AtanPositive.lo = N3.frac (194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06775f1a7cecadc9 : q11EdgeS005G013082E2AtanPositive.hi = N3.frac (194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E2AtanPositive_exact : atanP q11EdgeS005G013082E2AtanMagnitude = q11EdgeS005G013082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082E2AtanMagnitude q11EdgeS005G013082E2AtanReduced q11EdgeS005G013082E2AtanShifted q11EdgeS005G013082E2AtanPositive
    q11EdgeS005G013082E2AtanReduced_exact q11EdgeS005G013082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E2AtanMagnitude = N3.frac (258433625754247440319) (235140544831250000000) := by simp only [q11EdgeS005G013082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 235140544831250000000 < (258433625754247440319 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G013082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G013082E2AtanShifted.lo = N3.frac (172783287285139374432186182510981085703234125372360486073084846457782827077156546885862256611961302861858403713761406086542743796453859463764972072299284403307276998456108843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9973d8d4858ab24d
  have hBridge24 : q11EdgeS005G013082E2AtanShifted.hi = N3.frac (172783287285354093774910124353155609856994791453963974900344601273734875041438507127589400371941915286281285373628852027560493077780841723375825189178242604999190146870155477) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b970d4f6d8d2e318
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (172783287285354093774910124353155609856994791453963974900344601273734875041438507127589400371941915286281285373628852027560493077780841723375825189178242604999190146870155477 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082E2AtanShifted.hi) = N3.frac (194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (172783287285139374432186182510981085703234125372360486073084846457782827077156546885862256611961302861858403713761406086542743796453859463764972072299284403307276998456108843 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082E2AtanShifted.lo) = N3.frac (194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G013082E2AtanPositive.lo = N3.frac (194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7cace4db3e56497
  have hBridge46 : q11EdgeS005G013082E2AtanPositive.hi = N3.frac (194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06775f1a7cecadc9
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082E2AtanShifted.hi) = q11EdgeS005G013082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082E2AtanShifted.lo) = q11EdgeS005G013082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G013082E2AtanValue_exact : atanI q11EdgeS005G013082E2AtanArgument = q11EdgeS005G013082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082E2AtanArgument q11EdgeS005G013082E2AtanMagnitude q11EdgeS005G013082E2AtanPositive q11EdgeS005G013082E2AtanValue
    q11EdgeS005G013082E2AtanMagnitude_exact q11EdgeS005G013082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E2AtanArgument = N3.frac (-258433625754247440319) (235140544831250000000) := by simp only [q11EdgeS005G013082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-258433625754247440319 : Int) * 1 < (0 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082E2AtanPositive.lo = N3.frac (194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7cace4db3e56497
  have hBridge10 : q11EdgeS005G013082E2AtanPositive.hi = N3.frac (194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06775f1a7cecadc9
  have hBridge11 : (-q11EdgeS005G013082E2AtanPositive.hi) = N3.frac (-194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397) (((68187713623046875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : (-915404827970 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (-194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184587837166366923522118995005042465197593550871503720814418932871883208412412043103574277336551525080652330190609429295835750918943363575054568905268448787656938475569020928 rfl
  have hInt14 : (-194857553642805021282840699518094141474492936197143103764908513020861967857856771883130618326600786569078664169607852179959796851212728903003422652131979849209048580826077397 : Int) * 1099511627776 < ((-915404827970 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 49459591298207220183824068318130874185896355420575411633636399946990358030522187570579534264750622155636067724511115781323282924087442028258420817371935212343061524430979071 rfl
  have hBridge15 : (rdn (-q11EdgeS005G013082E2AtanPositive.hi)) = N3.frac (-915404827970) 1099511627776 := root129_rdn_cert (-915404827970 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G013082E2AtanPositive.lo) = N3.frac (-194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((-915404827968 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (-194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 186626824021876241751997236945302014318138104877160263462803305488310948149989633680910209625067405291548976420475863079548118655753852919239461999025643197729862710651256831 rfl
  have hInt19 : (-194857553642590301938946520533596746602202554798923748240731308673449524231334534977309106734405502991285013451733895502760605580310143918006774366037867619500570483798828843 : Int) * 1099511627776 ≤ (-915404827968 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47420604442697901953945826377871325065351801414918868985252027330562618292944596993243601976234741944739421494644681997610915187276952684073527723614740802270137289348743168 rfl
  have hBridge20 : (rup (-q11EdgeS005G013082E2AtanPositive.lo)) = N3.frac (-915404827968) 1099511627776 := root129_rup_cert (-915404827968 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G013082E2AtanValue.lo = N3.frac (-457702413985) (549755813888) := by simp only [q11EdgeS005G013082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G013082E2AtanValue.hi = N3.frac (-14303200437) (17179869184) := by simp only [q11EdgeS005G013082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-915404827970 : Int) * 549755813888 = (-457702413985 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G013082E2AtanPositive.hi)) = q11EdgeS005G013082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-915404827968 : Int) * 17179869184 = (-14303200437 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G013082E2AtanPositive.lo)) = q11EdgeS005G013082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G013082E2 : EV := ⟨⟨((-336120262337 : Rat) / 1099511627776), ((-84030065145 : Rat) / 274877906944)⟩, ⟨((1087497962823 : Rat) / 2199023255552), ((1087497965715 : Rat) / 2199023255552)⟩, ⟨((-457702413985 : Rat) / 549755813888), ((-14303200437 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS005G013082E2AtU_exact : edge q11EdgeS005G013082E2U q11EdgeS005G013082Y = q11EdgeS005G013082E2 := by
  refine q11Edge082_exact q11EdgeS005G013082E2U q11EdgeS005G013082Y q11EdgeS005G013082E2LogArgument q11EdgeS005G013082E2AtanArgument q11EdgeS005G013082E2LogValue q11EdgeS005G013082E2AtanValue q11EdgeS005G013082E2
    q11EdgeS005G013082E2LogArgument_exact q11EdgeS005G013082E2AtanArgument_exact q11EdgeS005G013082E2LogValue_exact q11EdgeS005G013082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E2U = N3.frac (-258433625754247440319) (213081574157867845000) := by simp only [q11EdgeS005G013082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (213081574157867845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-258433625754247440319 : Int) * 1 < (0 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G013082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082E2LogValue.lo = N3.frac (1087497962823) (1099511627776) := by simp only [q11EdgeS005G013082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082E2LogValue.hi = N3.frac (1087497965715) (1099511627776) := by simp only [q11EdgeS005G013082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1087497962823 : Int) * (2199023255552 : Int) = (1087497962823 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.lo) = N3.frac (1087497962823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1087497965715 : Int) * (2199023255552 : Int) = (1087497965715 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.hi) = N3.frac (1087497965715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082E2AtanValue.lo = N3.frac (-457702413985) (549755813888) := by simp only [q11EdgeS005G013082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082E2AtanValue.hi = N3.frac (-14303200437) (17179869184) := by simp only [q11EdgeS005G013082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1087497965715 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1111525289837 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1111525289837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-258433625754247440319 : Int) * (-1111525289837 : Int) * (468571336902779461306878525440000 : Int) = (287255510770116673834391834738003 : Int) * 213081574157867845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.hi) - (1 : Rat))) = N3.frac (287255510770116673834391834738003) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (-457702413985 : Int) * (1464285427821185816583995392 : Int) = (-1345304937437640493312890625 : Int) * 42616314831573569 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082E2AtanValue.lo) = N3.frac (-1345304937437640493312890625) (1464285427821185816583995392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((287255510770116673834391834738003 : Int) * 1464285427821185816583995392 + (-1345304937437640493312890625 : Int) * 468571336902779461306878525440000) * (468571336902779461306878525440000 : Int) = (-143242069209928284025733165261997 : Int) * 468571336902779461306878525440000 * 1464285427821185816583995392 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E2AtanValue.lo)) = N3.frac (-143242069209928284025733165261997) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1087497962823 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1111525292729 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1111525292729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-258433625754247440319 : Int) * (-1111525292729 : Int) * (468571336902779461306878525440000 : Int) = (287255511517506719515675432140551 : Int) * 213081574157867845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.lo) - (1 : Rat))) = N3.frac (287255511517506719515675432140551) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (45758919619412056768249856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (-14303200437 : Int) * (45758919619412056768249856 : Int) = (-42040779294834413640703125 : Int) * 42616314831573569 * 17179869184 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082E2AtanValue.hi) = N3.frac (-42040779294834413640703125) (45758919619412056768249856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (45758919619412056768249856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((287255511517506719515675432140551 : Int) * 45758919619412056768249856 + (-42040779294834413640703125 : Int) * 468571336902779461306878525440000) * (468571336902779461306878525440000 : Int) = (-143242068461597676165124567859449 : Int) * 468571336902779461306878525440000 * 45758919619412056768249856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E2AtanValue.hi)) = N3.frac (-143242068461597676165124567859449) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468571336902779461306878525440000 : Nat) := by decide +kernel
  have hInt79 : (-336120262337 : Int) * 468571336902779461306878525440000 ≤ (-143242069209928284025733165261997 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-143242069209928284025733165261997 : Int) * 1099511627776 < ((-336120262337 : Int)+1) * 468571336902779461306878525440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E2AtanValue.lo))) = N3.frac (-336120262337) 1099511627776 := root129_rdn_cert (-336120262337 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (468571336902779461306878525440000 : Nat) := by decide +kernel
  have hInt83 : ((-336120260580 : Int)-1) * 468571336902779461306878525440000 < (-143242068461597676165124567859449 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-143242068461597676165124567859449 : Int) * 1099511627776 ≤ (-336120260580 : Int) * 468571336902779461306878525440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E2AtanValue.hi))) = N3.frac (-336120260580) 1099511627776 := root129_rup_cert (-336120260580 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082E2.g.lo = N3.frac (-336120262337) (1099511627776) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-336120262337 : Int) * 1099511627776 = (-336120262337 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E2AtanValue.lo))) = q11EdgeS005G013082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082E2.g.hi = N3.frac (-84030065145) (274877906944) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-336120260580 : Int) * 274877906944 = (-84030065145 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E2AtanValue.hi))) = q11EdgeS005G013082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082E2.l.lo = N3.frac (1087497962823) (2199023255552) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1087497962823 : Int) * 2199023255552 = (1087497962823 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.lo) = q11EdgeS005G013082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082E2.l.hi = N3.frac (1087497965715) (2199023255552) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1087497965715 : Int) * 2199023255552 = (1087497965715 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E2LogValue.hi) = q11EdgeS005G013082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082E2.a.lo = N3.frac (-457702413985) (549755813888) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-457702413985 : Int) * 549755813888 = (-457702413985 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082E2AtanValue.lo = q11EdgeS005G013082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082E2.a.hi = N3.frac (-14303200437) (17179869184) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-14303200437 : Int) * 17179869184 = (-14303200437 : Int) * 17179869184 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082E2AtanValue.hi = q11EdgeS005G013082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082E2_exact : edge (q11EdgeS005G013082X - 2) q11EdgeS005G013082Y = q11EdgeS005G013082E2 := by
  rw [q11EdgeS005G013082E2U_exact]
  exact q11EdgeS005G013082E2AtU_exact

end Li2Lean.P0.Q11Data
end
