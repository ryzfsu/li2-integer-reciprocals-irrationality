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

def q11EdgeS005G013082F00U : Rat := ((274270309640422172181 : Rat) / 213081574157867845000)
def q11EdgeS005G013082F00LogArgument : Rat := ((130515278573790146610185268979030410296761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082F00AtanArgument : Rat := ((274270309640422172181 : Rat) / 235140544831250000000)
theorem q11EdgeS005G013082F00U_exact : q11EdgeS005G013082X + frequencyEdge 0 = q11EdgeS005G013082F00U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 2 + (1 : Int) * 213081574157867845000) * (213081574157867845000 : Int) = (274270309640422172181 : Int) * 213081574157867845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X + frequencyEdge 0) = N3.frac (274270309640422172181) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082F00U = N3.frac (274270309640422172181) (213081574157867845000) := by simp only [q11EdgeS005G013082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274270309640422172181 : Int) * 213081574157867845000 = (274270309640422172181 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X + frequencyEdge 0) = q11EdgeS005G013082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082F00LogArgument_exact : q11EdgeS005G013082F00U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082F00LogArgument := by
  have hBridge1 : q11EdgeS005G013082F00U = N3.frac (274270309640422172181) (213081574157867845000) := by simp only [q11EdgeS005G013082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274270309640422172181 : Int) * (274270309640422172181 : Int) * (45403757245594933818098316484944025000000 : Int) = (75224202750253055519208706479030410296761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F00U * q11EdgeS005G013082F00U) = N3.frac (75224202750253055519208706479030410296761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00U ^ 2) = (q11EdgeS005G013082F00U * q11EdgeS005G013082F00U) := pow_two q11EdgeS005G013082F00U
  have hBridge8 : (q11EdgeS005G013082F00U ^ 2) = N3.frac (75224202750253055519208706479030410296761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((75224202750253055519208706479030410296761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (130515278573790146610185268979030410296761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082F00U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (130515278573790146610185268979030410296761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082F00LogArgument = N3.frac (130515278573790146610185268979030410296761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (130515278573790146610185268979030410296761 : Int) * 45403757245594933818098316484944025000000 = (130515278573790146610185268979030410296761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082F00U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082F00AtanArgument_exact : q11EdgeS005G013082F00U / q11EdgeS005G013082Y = q11EdgeS005G013082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G013082F00U = N3.frac (274270309640422172181) (213081574157867845000) := by simp only [q11EdgeS005G013082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (274270309640422172181 : Int) * 42616314831573569 * (235140544831250000000 : Int) = (274270309640422172181 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F00U / q11EdgeS005G013082Y) = N3.frac (274270309640422172181) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082F00AtanArgument = N3.frac (274270309640422172181) (235140544831250000000) := by simp only [q11EdgeS005G013082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (274270309640422172181 : Int) * 235140544831250000000 = (274270309640422172181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082F00U / q11EdgeS005G013082Y) = q11EdgeS005G013082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082F00LogK : Int := 2
def q11EdgeS005G013082F00LogDown : Rat := ((790149731541 : Rat) / 1099511627776)
def q11EdgeS005G013082F00LogUp : Rat := ((395074865771 : Rat) / 549755813888)
def q11EdgeS005G013082F00LogY : Rat := ((-309361896235 : Rat) / 1889661359317)
theorem q11EdgeS005G013082F00LogK_exact : logRed q11EdgeS005G013082F00LogArgument = q11EdgeS005G013082F00LogK := by
  have hBridge1 : q11EdgeS005G013082F00LogArgument = N3.frac (130515278573790146610185268979030410296761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (6263639352139435144948218147909962584841 : Int) * 130515278573790146610185268979030410296761 + (-18005131833215115963172336902076699631578 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082F00LogArgument.num = (130515278573790146610185268979030410296761 : Int) ∧ q11EdgeS005G013082F00LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (6263639352139435144948218147909962584841) (-18005131833215115963172336902076699631578) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 130515278573790146610185268979030410296761 := by decide +kernel
  have hInt6 : (130515278573790146610185268979030410296761 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 130515278573790146610185268979030410296761 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (130515278573790146610185268979030410296761 : Int) * 1 * (90807514491189867636196632969888050000000 : Int) = (130515278573790146610185268979030410296761 : Int) * 45403757245594933818098316484944025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F00LogArgument / pow2z (1 : Int)) = N3.frac (130515278573790146610185268979030410296761) (90807514491189867636196632969888050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4 : Int) * 90807514491189867636196632969888050000000 < (130515278573790146610185268979030410296761 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G013082F00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082F00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 130515278573790146610185268979030410296761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G013082F00LogArgument (1) he hBridge42
theorem q11EdgeS005G013082F00LogDown_exact : rdn (q11EdgeS005G013082F00LogArgument / pow2z q11EdgeS005G013082F00LogK) = q11EdgeS005G013082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G013082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F00LogArgument = N3.frac (130515278573790146610185268979030410296761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (181615028982379735272393265939776100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (130515278573790146610185268979030410296761 : Int) * 1 * (181615028982379735272393265939776100000000 : Int) = (130515278573790146610185268979030410296761 : Int) * 45403757245594933818098316484944025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F00LogArgument / pow2z q11EdgeS005G013082F00LogK) = N3.frac (130515278573790146610185268979030410296761) (181615028982379735272393265939776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (181615028982379735272393265939776100000000 : Nat) := by decide +kernel
  have hInt17 : (790149731541 : Int) * 181615028982379735272393265939776100000000 ≤ (130515278573790146610185268979030410296761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (130515278573790146610185268979030410296761 : Int) * 1099511627776 < ((790149731541 : Int)+1) * 181615028982379735272393265939776100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082F00LogArgument / pow2z q11EdgeS005G013082F00LogK)) = N3.frac (790149731541) 1099511627776 := root129_rdn_cert (790149731541 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082F00LogDown = N3.frac (790149731541) (1099511627776) := by simp only [q11EdgeS005G013082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (790149731541 : Int) * 1099511627776 = (790149731541 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082F00LogArgument / pow2z q11EdgeS005G013082F00LogK)) = q11EdgeS005G013082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082F00LogUp_exact : rup (q11EdgeS005G013082F00LogArgument / pow2z q11EdgeS005G013082F00LogK) = q11EdgeS005G013082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G013082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F00LogArgument = N3.frac (130515278573790146610185268979030410296761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (181615028982379735272393265939776100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (130515278573790146610185268979030410296761 : Int) * 1 * (181615028982379735272393265939776100000000 : Int) = (130515278573790146610185268979030410296761 : Int) * 45403757245594933818098316484944025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F00LogArgument / pow2z q11EdgeS005G013082F00LogK) = N3.frac (130515278573790146610185268979030410296761) (181615028982379735272393265939776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (181615028982379735272393265939776100000000 : Nat) := by decide +kernel
  have hInt17 : ((790149731542 : Int)-1) * 181615028982379735272393265939776100000000 < (130515278573790146610185268979030410296761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (130515278573790146610185268979030410296761 : Int) * 1099511627776 ≤ (790149731542 : Int) * 181615028982379735272393265939776100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082F00LogArgument / pow2z q11EdgeS005G013082F00LogK)) = N3.frac (790149731542) 1099511627776 := root129_rup_cert (790149731542 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082F00LogUp = N3.frac (395074865771) (549755813888) := by simp only [q11EdgeS005G013082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (790149731542 : Int) * 549755813888 = (395074865771 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082F00LogArgument / pow2z q11EdgeS005G013082F00LogK)) = q11EdgeS005G013082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082F00LogY_exact : logCoordinate q11EdgeS005G013082F00LogDown = q11EdgeS005G013082F00LogY := by
  have hBridge1 : q11EdgeS005G013082F00LogDown = N3.frac (790149731541) (1099511627776) := by simp only [q11EdgeS005G013082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((790149731541 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309361896235 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082F00LogDown - (1 : Rat)) = N3.frac (-309361896235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((790149731541 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1889661359317 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082F00LogDown + (1 : Rat)) = N3.frac (1889661359317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-309361896235 : Int) * 1099511627776 * (1889661359317 : Int) = (-309361896235 : Int) * 1099511627776 * (1889661359317 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082F00LogDown - (1 : Rat)) / (q11EdgeS005G013082F00LogDown + (1 : Rat))) = N3.frac (-309361896235) (1889661359317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082F00LogDown = ((q11EdgeS005G013082F00LogDown - (1 : Rat)) / (q11EdgeS005G013082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082F00LogDown = N3.frac (-309361896235) (1889661359317) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-309361896235 : Int) * 1889661359317 = (-309361896235 : Int) * 1889661359317 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082F00LogDown = q11EdgeS005G013082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082F00LogH0 : Rat := ((57996369767951093333487218955391352612165915994050072453267558036295092669512112941059426327054419490182379581398677745199876 : Rat) / 57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451)
def q11EdgeS005G013082F00LogH1 : Rat := ((5453164016845348535994619542807980833198072065118056354596633037073093903234511108325037789769248673 : Rat) / 16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459)
def q11EdgeS005G013082F00LogH2 : Rat := ((4595666353762845300912443318285101050208446584503161792076234286822529117856 : Rat) / 22537674066272591085487245890560101827423528409555045131024215951865338043655)
def q11EdgeS005G013082F00LogH3 : Rat := ((1289216202655262665068911759048422298942895537641279 : Rat) / 8836273804162657717464612640374703232899246036034853)
def q11EdgeS005G013082F00LogH4 : Rat := ((40140363627432528174348404 : Rat) / 353511185236681446087942411)
def q11EdgeS005G013082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082F00LogP1 : Rat := ((95704782842114907175225 : Rat) / 3570820052895772182706489)
def q11EdgeS005G013082F00LogP2 : Rat := ((9159405458856371929467805738637818188853800625 : Rat) / 12750755850162565248866684906745603510677122707121)
def q11EdgeS005G013082F00LogP3 : Rat := ((876598910402730922585718519503980927147936650029427192060324089515625 : Rat) / 45530654679338567849469183617293135004896016989000091173786294852253208169)
def q11EdgeS005G013082F00LogP4 : Rat := ((83894708359727905214424194717106319255206271015920128241925274442998714979830510507250390625 : Rat) / 162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641)
def q11EdgeS005G013082F00LogP5 : Rat := ((8029124845170321290707968528209179939085277400626847376687394803498943903131509285679035118096955480518496572265625 : Rat) / 580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449)
def q11EdgeS005G013082F00LogP6 : Rat := ((768425649719255075686062667534750845925033979341036689657436054663938038080275387543798174253269184035788571444941963525889138047119140625 : Rat) / 2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561)
theorem q11EdgeS005G013082F00LogH6_exact : hsum (q11EdgeS005G013082F00LogY ^ 2) 6 0 = q11EdgeS005G013082F00LogH6 := by
  have hBridge1 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge8 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082F00LogH5_exact : hsum (q11EdgeS005G013082F00LogY ^ 2) 5 1 = q11EdgeS005G013082F00LogH5 := by
  have hBridge1 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge8 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95704782842114907175225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3570820052895772182706489 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH6)) = q11EdgeS005G013082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 5 0 q11EdgeS005G013082F00LogH6 q11EdgeS005G013082F00LogH5 q11EdgeS005G013082F00LogH6_exact hBridge32
theorem q11EdgeS005G013082F00LogH4_exact : hsum (q11EdgeS005G013082F00LogY ^ 2) 4 2 = q11EdgeS005G013082F00LogH4 := by
  have hBridge1 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge8 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F00LogH4 = N3.frac (40140363627432528174348404) (353511185236681446087942411) := by simp only [q11EdgeS005G013082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39279020581853494009771379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95704782842114907175225 : Int) * (1 : Int) * (39279020581853494009771379 : Int) = (95704782842114907175225 : Int) * 3570820052895772182706489 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH5) = N3.frac (95704782842114907175225) (39279020581853494009771379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39279020581853494009771379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (353511185236681446087942411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39279020581853494009771379 + (95704782842114907175225 : Int) * 9) * (353511185236681446087942411 : Int) = (40140363627432528174348404 : Int) * 9 * 39279020581853494009771379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH5)) = N3.frac (40140363627432528174348404) (353511185236681446087942411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353511185236681446087942411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (353511185236681446087942411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40140363627432528174348404 : Int) * 353511185236681446087942411 = (40140363627432528174348404 : Int) * 353511185236681446087942411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH5)) = q11EdgeS005G013082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 4 1 q11EdgeS005G013082F00LogH5 q11EdgeS005G013082F00LogH4 q11EdgeS005G013082F00LogH5_exact hBridge32
theorem q11EdgeS005G013082F00LogH3_exact : hsum (q11EdgeS005G013082F00LogY ^ 2) 3 3 = q11EdgeS005G013082F00LogH3 := by
  have hBridge1 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge8 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F00LogH3 = N3.frac (1289216202655262665068911759048422298942895537641279) (8836273804162657717464612640374703232899246036034853) := by simp only [q11EdgeS005G013082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F00LogH4 = N3.frac (40140363627432528174348404) (353511185236681446087942411) := by simp only [q11EdgeS005G013082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (353511185236681446087942411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1262324829166093959637801805767814747557035148004979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95704782842114907175225 : Int) * (40140363627432528174348404 : Int) * (1262324829166093959637801805767814747557035148004979 : Int) = (3841624784166957918729993325801078769408627090900 : Int) * 3570820052895772182706489 * 353511185236681446087942411 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH4) = N3.frac (3841624784166957918729993325801078769408627090900) (1262324829166093959637801805767814747557035148004979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1262324829166093959637801805767814747557035148004979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8836273804162657717464612640374703232899246036034853 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1262324829166093959637801805767814747557035148004979 + (3841624784166957918729993325801078769408627090900 : Int) * 7) * (8836273804162657717464612640374703232899246036034853 : Int) = (1289216202655262665068911759048422298942895537641279 : Int) * 7 * 1262324829166093959637801805767814747557035148004979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH4)) = N3.frac (1289216202655262665068911759048422298942895537641279) (8836273804162657717464612640374703232899246036034853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8836273804162657717464612640374703232899246036034853 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8836273804162657717464612640374703232899246036034853 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1289216202655262665068911759048422298942895537641279 : Int) * 8836273804162657717464612640374703232899246036034853 = (1289216202655262665068911759048422298942895537641279 : Int) * 8836273804162657717464612640374703232899246036034853 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH4)) = q11EdgeS005G013082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 3 2 q11EdgeS005G013082F00LogH4 q11EdgeS005G013082F00LogH3 q11EdgeS005G013082F00LogH4_exact hBridge32
theorem q11EdgeS005G013082F00LogH2_exact : hsum (q11EdgeS005G013082F00LogY ^ 2) 2 4 = q11EdgeS005G013082F00LogH2 := by
  have hBridge1 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge8 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F00LogH2 = N3.frac (4595666353762845300912443318285101050208446584503161792076234286822529117856) (22537674066272591085487245890560101827423528409555045131024215951865338043655) := by simp only [q11EdgeS005G013082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F00LogH3 = N3.frac (1289216202655262665068911759048422298942895537641279) (8836273804162657717464612640374703232899246036034853) := by simp only [q11EdgeS005G013082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8836273804162657717464612640374703232899246036034853 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4507534813254518217097449178112020365484705681911009026204843190373067608731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95704782842114907175225 : Int) * (1289216202655262665068911759048422298942895537641279 : Int) * (4507534813254518217097449178112020365484705681911009026204843190373067608731 : Int) = (17626308101665416762998828034616136944748180518430553174278219289892301825 : Int) * 3570820052895772182706489 * 8836273804162657717464612640374703232899246036034853 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH3) = N3.frac (17626308101665416762998828034616136944748180518430553174278219289892301825) (4507534813254518217097449178112020365484705681911009026204843190373067608731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4507534813254518217097449178112020365484705681911009026204843190373067608731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22537674066272591085487245890560101827423528409555045131024215951865338043655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4507534813254518217097449178112020365484705681911009026204843190373067608731 + (17626308101665416762998828034616136944748180518430553174278219289892301825 : Int) * 5) * (22537674066272591085487245890560101827423528409555045131024215951865338043655 : Int) = (4595666353762845300912443318285101050208446584503161792076234286822529117856 : Int) * 5 * 4507534813254518217097449178112020365484705681911009026204843190373067608731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH3)) = N3.frac (4595666353762845300912443318285101050208446584503161792076234286822529117856) (22537674066272591085487245890560101827423528409555045131024215951865338043655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22537674066272591085487245890560101827423528409555045131024215951865338043655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22537674066272591085487245890560101827423528409555045131024215951865338043655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4595666353762845300912443318285101050208446584503161792076234286822529117856 : Int) * 22537674066272591085487245890560101827423528409555045131024215951865338043655 = (4595666353762845300912443318285101050208446584503161792076234286822529117856 : Int) * 22537674066272591085487245890560101827423528409555045131024215951865338043655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH3)) = q11EdgeS005G013082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 2 3 q11EdgeS005G013082F00LogH3 q11EdgeS005G013082F00LogH2 q11EdgeS005G013082F00LogH3_exact hBridge32
theorem q11EdgeS005G013082F00LogH1_exact : hsum (q11EdgeS005G013082F00LogY ^ 2) 1 5 = q11EdgeS005G013082F00LogH1 := by
  have hBridge1 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge8 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F00LogH1 = N3.frac (5453164016845348535994619542807980833198072065118056354596633037073093903234511108325037789769248673) (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459) := by simp only [q11EdgeS005G013082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F00LogH2 = N3.frac (4595666353762845300912443318285101050208446584503161792076234286822529117856) (22537674066272591085487245890560101827423528409555045131024215951865338043655) := by simp only [q11EdgeS005G013082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22537674066272591085487245890560101827423528409555045131024215951865338043655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95704782842114907175225 : Int) * (4595666353762845300912443318285101050208446584503161792076234286822529117856 : Int) * (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 : Int) = (87965450080337426826170599267039199566196517151382967053501623262214704057476874777715028813663520 : Int) * 3570820052895772182706489 * 22537674066272591085487245890560101827423528409555045131024215951865338043655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH2) = N3.frac (87965450080337426826170599267039199566196517151382967053501623262214704057476874777715028813663520) (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 + (87965450080337426826170599267039199566196517151382967053501623262214704057476874777715028813663520 : Int) * 3) * (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 : Int) = (5453164016845348535994619542807980833198072065118056354596633037073093903234511108325037789769248673 : Int) * 3 * 16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH2)) = N3.frac (5453164016845348535994619542807980833198072065118056354596633037073093903234511108325037789769248673) (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5453164016845348535994619542807980833198072065118056354596633037073093903234511108325037789769248673 : Int) * 16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 = (5453164016845348535994619542807980833198072065118056354596633037073093903234511108325037789769248673 : Int) * 16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH2)) = q11EdgeS005G013082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 1 4 q11EdgeS005G013082F00LogH2 q11EdgeS005G013082F00LogH1 q11EdgeS005G013082F00LogH2_exact hBridge32
theorem q11EdgeS005G013082F00LogH0_exact : hsum (q11EdgeS005G013082F00LogY ^ 2) 0 6 = q11EdgeS005G013082F00LogH0 := by
  have hBridge1 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge8 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F00LogH0 = N3.frac (57996369767951093333487218955391352612165915994050072453267558036295092669512112941059426327054419490182379581398677745199876) (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451) := by simp only [q11EdgeS005G013082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F00LogH1 = N3.frac (5453164016845348535994619542807980833198072065118056354596633037073093903234511108325037789769248673) (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459) := by simp only [q11EdgeS005G013082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95704782842114907175225 : Int) * (5453164016845348535994619542807980833198072065118056354596633037073093903234511108325037789769248673 : Int) * (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 : Int) = (521893878034619119208381997140798859513182357407318798873707611429292447336719028944556327183501107612525430435585009726425 : Int) * 3570820052895772182706489 * 16095595700295033327505346830622824900895626643900020162629394241432637597531102700641968282866755459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH1) = N3.frac (521893878034619119208381997140798859513182357407318798873707611429292447336719028944556327183501107612525430435585009726425) (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 + (521893878034619119208381997140798859513182357407318798873707611429292447336719028944556327183501107612525430435585009726425 : Int) * 1) * (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 : Int) = (57996369767951093333487218955391352612165915994050072453267558036295092669512112941059426327054419490182379581398677745199876 : Int) * 1 * 57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH1)) = N3.frac (57996369767951093333487218955391352612165915994050072453267558036295092669512112941059426327054419490182379581398677745199876) (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57996369767951093333487218955391352612165915994050072453267558036295092669512112941059426327054419490182379581398677745199876 : Int) * 57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 = (57996369767951093333487218955391352612165915994050072453267558036295092669512112941059426327054419490182379581398677745199876 : Int) * 57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082F00LogY ^ 2) * q11EdgeS005G013082F00LogH1)) = q11EdgeS005G013082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 0 5 q11EdgeS005G013082F00LogH1 q11EdgeS005G013082F00LogH0 q11EdgeS005G013082F00LogH1_exact hBridge32
theorem q11EdgeS005G013082F00LogP0_exact : (q11EdgeS005G013082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082F00LogP0 := by
  have hBridge1 : q11EdgeS005G013082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082F00LogP1_exact : (q11EdgeS005G013082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082F00LogP1 := by
  have hBridge1 : q11EdgeS005G013082F00LogP1 = N3.frac (95704782842114907175225) (3570820052895772182706489) := by simp only [q11EdgeS005G013082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge10 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (95704782842114907175225 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1 * 3570820052895772182706489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F00LogP0 * (q11EdgeS005G013082F00LogY ^ 2)) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (95704782842114907175225 : Int) * 3570820052895772182706489 = (95704782842114907175225 : Int) * 3570820052895772182706489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F00LogP0 * (q11EdgeS005G013082F00LogY ^ 2)) = q11EdgeS005G013082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 0 q11EdgeS005G013082F00LogP0 q11EdgeS005G013082F00LogP1 q11EdgeS005G013082F00LogP0_exact hBridge19
theorem q11EdgeS005G013082F00LogP2_exact : (q11EdgeS005G013082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082F00LogP2 := by
  have hBridge1 : q11EdgeS005G013082F00LogP2 = N3.frac (9159405458856371929467805738637818188853800625) (12750755850162565248866684906745603510677122707121) := by simp only [q11EdgeS005G013082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F00LogP1 = N3.frac (95704782842114907175225) (3570820052895772182706489) := by simp only [q11EdgeS005G013082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge10 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge9.trans hBridge8
  have hInt11 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12750755850162565248866684906745603510677122707121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95704782842114907175225 : Int) * (95704782842114907175225 : Int) * (12750755850162565248866684906745603510677122707121 : Int) = (9159405458856371929467805738637818188853800625 : Int) * 3570820052895772182706489 * 3570820052895772182706489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F00LogP1 * (q11EdgeS005G013082F00LogY ^ 2)) = N3.frac (9159405458856371929467805738637818188853800625) (12750755850162565248866684906745603510677122707121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12750755850162565248866684906745603510677122707121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12750755850162565248866684906745603510677122707121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9159405458856371929467805738637818188853800625 : Int) * 12750755850162565248866684906745603510677122707121 = (9159405458856371929467805738637818188853800625 : Int) * 12750755850162565248866684906745603510677122707121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F00LogP1 * (q11EdgeS005G013082F00LogY ^ 2)) = q11EdgeS005G013082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 1 q11EdgeS005G013082F00LogP1 q11EdgeS005G013082F00LogP2 q11EdgeS005G013082F00LogP1_exact hBridge19
theorem q11EdgeS005G013082F00LogP3_exact : (q11EdgeS005G013082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082F00LogP3 := by
  have hBridge1 : q11EdgeS005G013082F00LogP3 = N3.frac (876598910402730922585718519503980927147936650029427192060324089515625) (45530654679338567849469183617293135004896016989000091173786294852253208169) := by simp only [q11EdgeS005G013082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F00LogP2 = N3.frac (9159405458856371929467805738637818188853800625) (12750755850162565248866684906745603510677122707121) := by simp only [q11EdgeS005G013082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge10 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge9.trans hBridge8
  have hInt11 : (12750755850162565248866684906745603510677122707121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (45530654679338567849469183617293135004896016989000091173786294852253208169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9159405458856371929467805738637818188853800625 : Int) * (95704782842114907175225 : Int) * (45530654679338567849469183617293135004896016989000091173786294852253208169 : Int) = (876598910402730922585718519503980927147936650029427192060324089515625 : Int) * 12750755850162565248866684906745603510677122707121 * 3570820052895772182706489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F00LogP2 * (q11EdgeS005G013082F00LogY ^ 2)) = N3.frac (876598910402730922585718519503980927147936650029427192060324089515625) (45530654679338567849469183617293135004896016989000091173786294852253208169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45530654679338567849469183617293135004896016989000091173786294852253208169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (45530654679338567849469183617293135004896016989000091173786294852253208169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (876598910402730922585718519503980927147936650029427192060324089515625 : Int) * 45530654679338567849469183617293135004896016989000091173786294852253208169 = (876598910402730922585718519503980927147936650029427192060324089515625 : Int) * 45530654679338567849469183617293135004896016989000091173786294852253208169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F00LogP2 * (q11EdgeS005G013082F00LogY ^ 2)) = q11EdgeS005G013082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 2 q11EdgeS005G013082F00LogP2 q11EdgeS005G013082F00LogP3 q11EdgeS005G013082F00LogP2_exact hBridge19
theorem q11EdgeS005G013082F00LogP4_exact : (q11EdgeS005G013082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082F00LogP4 := by
  have hBridge1 : q11EdgeS005G013082F00LogP4 = N3.frac (83894708359727905214424194717106319255206271015920128241925274442998714979830510507250390625) (162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641) := by simp only [q11EdgeS005G013082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F00LogP3 = N3.frac (876598910402730922585718519503980927147936650029427192060324089515625) (45530654679338567849469183617293135004896016989000091173786294852253208169) := by simp only [q11EdgeS005G013082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge10 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge9.trans hBridge8
  have hInt11 : (45530654679338567849469183617293135004896016989000091173786294852253208169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (876598910402730922585718519503980927147936650029427192060324089515625 : Int) * (95704782842114907175225 : Int) * (162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641 : Int) = (83894708359727905214424194717106319255206271015920128241925274442998714979830510507250390625 : Int) * 45530654679338567849469183617293135004896016989000091173786294852253208169 * 3570820052895772182706489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F00LogP3 * (q11EdgeS005G013082F00LogY ^ 2)) = N3.frac (83894708359727905214424194717106319255206271015920128241925274442998714979830510507250390625) (162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (83894708359727905214424194717106319255206271015920128241925274442998714979830510507250390625 : Int) * 162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641 = (83894708359727905214424194717106319255206271015920128241925274442998714979830510507250390625 : Int) * 162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F00LogP3 * (q11EdgeS005G013082F00LogY ^ 2)) = q11EdgeS005G013082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 3 q11EdgeS005G013082F00LogP3 q11EdgeS005G013082F00LogP4 q11EdgeS005G013082F00LogP3_exact hBridge19
theorem q11EdgeS005G013082F00LogP5_exact : (q11EdgeS005G013082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082F00LogP5 := by
  have hBridge1 : q11EdgeS005G013082F00LogP5 = N3.frac (8029124845170321290707968528209179939085277400626847376687394803498943903131509285679035118096955480518496572265625) (580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449) := by simp only [q11EdgeS005G013082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F00LogP4 = N3.frac (83894708359727905214424194717106319255206271015920128241925274442998714979830510507250390625) (162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641) := by simp only [q11EdgeS005G013082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge10 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge9.trans hBridge8
  have hInt11 : (162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (83894708359727905214424194717106319255206271015920128241925274442998714979830510507250390625 : Int) * (95704782842114907175225 : Int) * (580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449 : Int) = (8029124845170321290707968528209179939085277400626847376687394803498943903131509285679035118096955480518496572265625 : Int) * 162581774750454882096013604349725504049450774180808284471003982236693309065970734349918871544108641 * 3570820052895772182706489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F00LogP4 * (q11EdgeS005G013082F00LogY ^ 2)) = N3.frac (8029124845170321290707968528209179939085277400626847376687394803498943903131509285679035118096955480518496572265625) (580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8029124845170321290707968528209179939085277400626847376687394803498943903131509285679035118096955480518496572265625 : Int) * 580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449 = (8029124845170321290707968528209179939085277400626847376687394803498943903131509285679035118096955480518496572265625 : Int) * 580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F00LogP4 * (q11EdgeS005G013082F00LogY ^ 2)) = q11EdgeS005G013082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 4 q11EdgeS005G013082F00LogP4 q11EdgeS005G013082F00LogP5 q11EdgeS005G013082F00LogP4_exact hBridge19
theorem q11EdgeS005G013082F00LogP6_exact : (q11EdgeS005G013082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082F00LogP6 := by
  have hBridge1 : q11EdgeS005G013082F00LogP6 = N3.frac (768425649719255075686062667534750845925033979341036689657436054663938038080275387543798174253269184035788571444941963525889138047119140625) (2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561) := by simp only [q11EdgeS005G013082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F00LogP5 = N3.frac (8029124845170321290707968528209179939085277400626847376687394803498943903131509285679035118096955480518496572265625) (580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449) := by simp only [q11EdgeS005G013082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge10 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge9.trans hBridge8
  have hInt11 : (580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8029124845170321290707968528209179939085277400626847376687394803498943903131509285679035118096955480518496572265625 : Int) * (95704782842114907175225 : Int) * (2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561 : Int) = (768425649719255075686062667534750845925033979341036689657436054663938038080275387543798174253269184035788571444941963525889138047119140625 : Int) * 580550261514307820346250878366167209622754885218613673276705559847129295173488827395099696968393114975453072231950431671449 * 3570820052895772182706489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F00LogP5 * (q11EdgeS005G013082F00LogY ^ 2)) = N3.frac (768425649719255075686062667534750845925033979341036689657436054663938038080275387543798174253269184035788571444941963525889138047119140625) (2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (768425649719255075686062667534750845925033979341036689657436054663938038080275387543798174253269184035788571444941963525889138047119140625 : Int) * 2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561 = (768425649719255075686062667534750845925033979341036689657436054663938038080275387543798174253269184035788571444941963525889138047119140625 : Int) * 2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F00LogP5 * (q11EdgeS005G013082F00LogY ^ 2)) = q11EdgeS005G013082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00LogY ^ 2) 5 q11EdgeS005G013082F00LogP5 q11EdgeS005G013082F00LogP6 q11EdgeS005G013082F00LogP5_exact hBridge19
def q11EdgeS005G013082F00LogPositive : QI := ⟨((1160969310313 : Rat) / 1099511627776), ((580484655295 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082F00LogPositive_exact : logPos q11EdgeS005G013082F00LogArgument q11EdgeS005G013082F00LogK = q11EdgeS005G013082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082F00LogArgument q11EdgeS005G013082F00LogK q11EdgeS005G013082F00LogDown q11EdgeS005G013082F00LogUp q11EdgeS005G013082F00LogY q11EdgeS005G013082F00LogH0 q11EdgeS005G013082F00LogP6 q11EdgeS005G013082F00LogPositive
    q11EdgeS005G013082F00LogDown_exact q11EdgeS005G013082F00LogUp_exact q11EdgeS005G013082F00LogY_exact q11EdgeS005G013082F00LogH0_exact q11EdgeS005G013082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F00LogDown = N3.frac (790149731541) (1099511627776) := by simp only [q11EdgeS005G013082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082F00LogUp = N3.frac (395074865771) (549755813888) := by simp only [q11EdgeS005G013082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082F00LogY = N3.frac (-309361896235) (1889661359317) := by simp only [q11EdgeS005G013082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082F00LogH0 = N3.frac (57996369767951093333487218955391352612165915994050072453267558036295092669512112941059426327054419490182379581398677745199876) (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451) := by simp only [q11EdgeS005G013082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082F00LogP6 = N3.frac (768425649719255075686062667534750845925033979341036689657436054663938038080275387543798174253269184035788571444941963525889138047119140625) (2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561) := by simp only [q11EdgeS005G013082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (790149731541 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1889661359317 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-309361896235 : Int) * 1 < (0 : Int) * 1889661359317 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G013082F00LogY) = N3.frac (309361896235) (1889661359317) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-309361896235) (1889661359317))
  have hInt18 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-309361896235 : Int) * (57996369767951093333487218955391352612165915994050072453267558036295092669512112941059426327054419490182379581398677745199876 : Int) * (108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967 : Int) = (-17941866926159577164389073281176504720621168302355045391681990175916162822265315431747626918358836495519962913286040480776727808446866860 : Int) * 1889661359317 * 57474475889916474214278836958250553752652733636642753654393850424865800222175393912114869999870918382569854150963092735473451 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogH0) = N3.frac (-17941866926159577164389073281176504720621168302355045391681990175916162822265315431747626918358836495519962913286040480776727808446866860) (108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-17941866926159577164389073281176504720621168302355045391681990175916162822265315431747626918358836495519962913286040480776727808446866860 : Int) * (108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967 : Int) = (-35883733852319154328778146562353009441242336604710090783363980351832325644530630863495253836717672991039925826572080961553455616893733720 : Int) * 1 * 108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogH0)) = N3.frac (-35883733852319154328778146562353009441242336604710090783363980351832325644530630863495253836717672991039925826572080961553455616893733720) (108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3917344558494075324784570562075470500188628096530548040524050897595400042892557895858766457572494158306574916592733012763977464805672068681341713041956131820837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (309361896235 : Int) * (768425649719255075686062667534750845925033979341036689657436054663938038080275387543798174253269184035788571444941963525889138047119140625 : Int) * (3917344558494075324784570562075470500188628096530548040524050897595400042892557895858766457572494158306574916592733012763977464805672068681341713041956131820837 : Int) = (237721616112760645605888790389592894453638834505750926063131630439092987133059633041548902301122309921202742565749019735893270260646462122713623046875 : Int) * 1889661359317 * 2073040515529175024720300733650729833027901132766245754320444350831338126377501753104905608560014525011542193557694554840176678937602206352848332561 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) = N3.frac (237721616112760645605888790389592894453638834505750926063131630439092987133059633041548902301122309921202742565749019735893270260646462122713623046875) (3917344558494075324784570562075470500188628096530548040524050897595400042892557895858766457572494158306574916592733012763977464805672068681341713041956131820837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1889661359317 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-309361896235 : Int) * (-309361896235 : Int) * (3570820052895772182706489 : Int) = (95704782842114907175225 : Int) * 1889661359317 * 1889661359317 := by decide +kernel
  have hBridge37 : (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) = N3.frac (95704782842114907175225) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G013082F00LogY ^ 2) = (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogY) := pow_two q11EdgeS005G013082F00LogY
  have hBridge39 : (q11EdgeS005G013082F00LogY ^ 2) = N3.frac (95704782842114907175225) (3570820052895772182706489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3570820052895772182706489 - (95704782842114907175225 : Int) * 1) * (3570820052895772182706489 : Int) = (3475115270053657275531264 : Int) * 1 * 3570820052895772182706489 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2)) = N3.frac (3475115270053657275531264) (3570820052895772182706489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3917344558494075324784570562075470500188628096530548040524050897595400042892557895858766457572494158306574916592733012763977464805672068681341713041956131820837 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3570820052895772182706489 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3812352258480418183276760598495024628673740885231492744177263066641407271566254299241987708500837371011571488174531734201156527827100033458554089244302258470912 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3475115270053657275531264 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (237721616112760645605888790389592894453638834505750926063131630439092987133059633041548902301122309921202742565749019735893270260646462122713623046875 : Int) * 3570820052895772182706489 * (3812352258480418183276760598495024628673740885231492744177263066641407271566254299241987708500837371011571488174531734201156527827100033458554089244302258470912 : Int) = (237721616112760645605888790389592894453638834505750926063131630439092987133059633041548902301122309921202742565749019735893270260646462122713623046875 : Int) * 3917344558494075324784570562075470500188628096530548040524050897595400042892557895858766457572494158306574916592733012763977464805672068681341713041956131820837 * (3475115270053657275531264 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) / ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2))) = N3.frac (237721616112760645605888790389592894453638834505750926063131630439092987133059633041548902301122309921202742565749019735893270260646462122713623046875) (3812352258480418183276760598495024628673740885231492744177263066641407271566254299241987708500837371011571488174531734201156527827100033458554089244302258470912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3812352258480418183276760598495024628673740885231492744177263066641407271566254299241987708500837371011571488174531734201156527827100033458554089244302258470912 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1906176129240209091638380299247512314336870442615746372088631533320703635783127149620993854250418685505785744087265867100578263913550016729277044622151129235456 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (237721616112760645605888790389592894453638834505750926063131630439092987133059633041548902301122309921202742565749019735893270260646462122713623046875 : Int) * (1906176129240209091638380299247512314336870442615746372088631533320703635783127149620993854250418685505785744087265867100578263913550016729277044622151129235456 : Int) = (237721616112760645605888790389592894453638834505750926063131630439092987133059633041548902301122309921202742565749019735893270260646462122713623046875 : Int) * 1 * 3812352258480418183276760598495024628673740885231492744177263066641407271566254299241987708500837371011571488174531734201156527827100033458554089244302258470912 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) / ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2)))) = N3.frac (237721616112760645605888790389592894453638834505750926063131630439092987133059633041548902301122309921202742565749019735893270260646462122713623046875) (1906176129240209091638380299247512314336870442615746372088631533320703635783127149620993854250418685505785744087265867100578263913550016729277044622151129235456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G013082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G013082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G013082F00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G013082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((395074865771 : Int) * 1099511627776 - (790149731541 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G013082F00LogUp - q11EdgeS005G013082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (790149731541 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (790149731541 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (790149731541 : Int) = (1 : Int) * 1099511627776 * (790149731541 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082F00LogUp - q11EdgeS005G013082F00LogDown) / q11EdgeS005G013082F00LogDown) = N3.frac (1) (790149731541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1906176129240209091638380299247512314336870442615746372088631533320703635783127149620993854250418685505785744087265867100578263913550016729277044622151129235456 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-35883733852319154328778146562353009441242336604710090783363980351832325644530630863495253836717672991039925826572080961553455616893733720 : Int) * 1906176129240209091638380299247512314336870442615746372088631533320703635783127149620993854250418685505785744087265867100578263913550016729277044622151129235456 - (237721616112760645605888790389592894453638834505750926063131630439092987133059633041548902301122309921202742565749019735893270260646462122713623046875 : Int) * 108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967) * (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 : Int) = (-20783351917300753584359096604000350561044213022882787540187796299922529723771224042907571746685388019504524099222738832192803008840979957414766776856923819050555 : Int) * 108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967 * 1906176129240209091638380299247512314336870442615746372088631533320703635783127149620993854250418685505785744087265867100578263913550016729277044622151129235456 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) / ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2))))) = N3.frac (-20783351917300753584359096604000350561044213022882787540187796299922529723771224042907571746685388019504524099222738832192803008840979957414766776856923819050555) (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G013082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-20783351917300753584359096604000350561044213022882787540187796299922529723771224042907571746685388019504524099222738832192803008840979957414766776856923819050555 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048) * (29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000 : Int) = (31671451720481692779386029708065395417173705119312857386330310281489338995720418146344397479228168155213388081573749625260146345440319844087335845894983187767947870976248770441 : Int) * 62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) / ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2))))) + ((q11EdgeS005G013082F00LogK : Rat) * L2.lo)) = N3.frac (31671451720481692779386029708065395417173705119312857386330310281489338995720418146344397479228168155213388081573749625260146345440319844087335845894983187767947870976248770441) (29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1906176129240209091638380299247512314336870442615746372088631533320703635783127149620993854250418685505785744087265867100578263913550016729277044622151129235456 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-35883733852319154328778146562353009441242336604710090783363980351832325644530630863495253836717672991039925826572080961553455616893733720 : Int) * 1906176129240209091638380299247512314336870442615746372088631533320703635783127149620993854250418685505785744087265867100578263913550016729277044622151129235456 + (237721616112760645605888790389592894453638834505750926063131630439092987133059633041548902301122309921202742565749019735893270260646462122713623046875 : Int) * 108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967) * (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 : Int) = (-20783351901611126920916893994011690395331081988942624462808235179755842114791086892125635965943160467630451644423357822853367706272024120212100276757824697956805 : Int) * 108607296236171707917346126577393558982505740038474274630879852623537486025140915466756911678204823245344113634615352743213089322224992967 * 1906176129240209091638380299247512314336870442615746372088631533320703635783127149620993854250418685505785744087265867100578263913550016729277044622151129235456 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) / ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2))))) = N3.frac (-20783351901611126920916893994011690395331081988942624462808235179755842114791086892125635965943160467630451644423357822853367706272024120212100276757824697956805) (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (790149731541 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-20783351901611126920916893994011690395331081988942624462808235179755842114791086892125635965943160467630451644423357822853367706272024120212100276757824697956805 : Int) * 790149731541 + (1 : Int) * 62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048) * (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 : Int) = (-20783351901531516930868238398876464217665002970489135961116924282044575735915627768531730939260071996447117211684676043256263811475803686360694085696987150055877 : Int) * 62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 * 790149731541 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) / ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2))))) + ((q11EdgeS005G013082F00LogUp - q11EdgeS005G013082F00LogDown) / q11EdgeS005G013082F00LogDown)) = N3.frac (-20783351901531516930868238398876464217665002970489135961116924282044575735915627768531730939260071996447117211684676043256263811475803686360694085696987150055877) (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G013082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-20783351901531516930868238398876464217665002970489135961116924282044575735915627768531730939260071996447117211684676043256263811475803686360694085696987150055877 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048) * (29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000 : Int) = (31671451728001050772329157258979082237884527774105637018811458747165929556830650478371359400627762660014371740325518892428153746179482202506139469370168090959900712231943147639 : Int) * 62903812264926900024066549875167906373116724606319630278924840599583219980843195937492797190263816621690929554879773614319082709147150552066142472530987264770048 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) / ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2))))) + ((q11EdgeS005G013082F00LogUp - q11EdgeS005G013082F00LogDown) / q11EdgeS005G013082F00LogDown)) + ((q11EdgeS005G013082F00LogK : Rat) * L2.hi)) = N3.frac (31671451728001050772329157258979082237884527774105637018811458747165929556830650478371359400627762660014371740325518892428153746179482202506139469370168090959900712231943147639) (29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1160969310313 : Int) * 29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000 ≤ (31671451720481692779386029708065395417173705119312857386330310281489338995720418146344397479228168155213388081573749625260146345440319844087335845894983187767947870976248770441 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (31671451720481692779386029708065395417173705119312857386330310281489338995720418146344397479228168155213388081573749625260146345440319844087335845894983187767947870976248770441 : Int) * 1099511627776 < ((1160969310313 : Int)+1) * 29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) / ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2))))) + ((q11EdgeS005G013082F00LogK : Rat) * L2.lo))) = N3.frac (1160969310313) 1099511627776 := root129_rdn_cert (1160969310313 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1160969310590 : Int)-1) * 29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000 < (31671451728001050772329157258979082237884527774105637018811458747165929556830650478371359400627762660014371740325518892428153746179482202506139469370168090959900712231943147639 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (31671451728001050772329157258979082237884527774105637018811458747165929556830650478371359400627762660014371740325518892428153746179482202506139469370168090959900712231943147639 : Int) * 1099511627776 ≤ (1160969310590 : Int) * 29994875080550622951539301812728837191160547545585456027471943187514886846944425553079985232479008017392601754608046347770253519605231548340865360513204224000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) / ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2))))) + ((q11EdgeS005G013082F00LogUp - q11EdgeS005G013082F00LogDown) / q11EdgeS005G013082F00LogDown)) + ((q11EdgeS005G013082F00LogK : Rat) * L2.hi))) = N3.frac (1160969310590) 1099511627776 := root129_rup_cert (1160969310590 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G013082F00LogPositive.lo = N3.frac (1160969310313) (1099511627776) := by simp only [q11EdgeS005G013082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G013082F00LogPositive.hi = N3.frac (580484655295) (549755813888) := by simp only [q11EdgeS005G013082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1160969310313 : Int) * 1099511627776 = (1160969310313 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) / ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2))))) + ((q11EdgeS005G013082F00LogK : Rat) * L2.lo))) = q11EdgeS005G013082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1160969310590 : Int) * 549755813888 = (580484655295 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G013082F00LogY * q11EdgeS005G013082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F00LogY) * q11EdgeS005G013082F00LogP6) / ((1 : Rat) - (q11EdgeS005G013082F00LogY ^ 2))))) + ((q11EdgeS005G013082F00LogUp - q11EdgeS005G013082F00LogDown) / q11EdgeS005G013082F00LogDown)) + ((q11EdgeS005G013082F00LogK : Rat) * L2.hi))) = q11EdgeS005G013082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G013082F00LogValue : QI := ⟨((1160969310313 : Rat) / 1099511627776), ((580484655295 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082F00LogValue_exact : logI q11EdgeS005G013082F00LogArgument = q11EdgeS005G013082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082F00LogArgument q11EdgeS005G013082F00LogK q11EdgeS005G013082F00LogPositive q11EdgeS005G013082F00LogValue q11EdgeS005G013082F00LogK_exact q11EdgeS005G013082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F00LogArgument = N3.frac (130515278573790146610185268979030410296761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (130515278573790146610185268979030410296761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082F00LogPositive.lo = N3.frac (1160969310313) (1099511627776) := by simp only [q11EdgeS005G013082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082F00LogPositive.hi = N3.frac (580484655295) (549755813888) := by simp only [q11EdgeS005G013082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082F00LogValue.lo = N3.frac (1160969310313) (1099511627776) := by simp only [q11EdgeS005G013082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082F00LogValue.hi = N3.frac (580484655295) (549755813888) := by simp only [q11EdgeS005G013082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1160969310313 : Int) * 1099511627776 = (1160969310313 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082F00LogPositive.lo = q11EdgeS005G013082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (580484655295 : Int) * 549755813888 = (580484655295 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082F00LogPositive.hi = q11EdgeS005G013082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082F00AtanMagnitude : Rat := ((274270309640422172181 : Rat) / 235140544831250000000)
def q11EdgeS005G013082F00AtanReduced : Rat := ((235140544831250000000 : Rat) / 274270309640422172181)
def q11EdgeS005G013082F00AtanRatio : Rat := ((117751250403733483457 : Rat) / 1802502873055438688724)
def q11EdgeS005G013082F00AtanDown : Rat := ((8978409337 : Rat) / 137438953472)
def q11EdgeS005G013082F00AtanUp : Rat := ((71827274697 : Rat) / 1099511627776)
def q11EdgeS005G013082F00AtanIndex : Nat := 3
theorem q11EdgeS005G013082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082F00AtanArgument = q11EdgeS005G013082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082F00AtanArgument = N3.frac (274270309640422172181) (235140544831250000000) := by simp only [q11EdgeS005G013082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 235140544831250000000 ≤ (274270309640422172181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G013082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082F00AtanMagnitude = N3.frac (274270309640422172181) (235140544831250000000) := by simp only [q11EdgeS005G013082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (274270309640422172181 : Int) * 235140544831250000000 = (274270309640422172181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082F00AtanArgument = q11EdgeS005G013082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082F00AtanMagnitude = q11EdgeS005G013082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G013082F00AtanMagnitude = N3.frac (274270309640422172181) (235140544831250000000) := by simp only [q11EdgeS005G013082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 235140544831250000000 < (274270309640422172181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (274270309640422172181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (274270309640422172181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 235140544831250000000 * (274270309640422172181 : Int) = (235140544831250000000 : Int) * 1 * (274270309640422172181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G013082F00AtanMagnitude) = N3.frac (235140544831250000000) (274270309640422172181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G013082F00AtanReduced = N3.frac (235140544831250000000) (274270309640422172181) := by simp only [q11EdgeS005G013082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (274270309640422172181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274270309640422172181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (235140544831250000000 : Int) * 274270309640422172181 = (235140544831250000000 : Int) * 274270309640422172181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G013082F00AtanMagnitude) = q11EdgeS005G013082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G013082F00AtanIndex_exact : atIdx q11EdgeS005G013082F00AtanReduced = q11EdgeS005G013082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G013082F00AtanReduced = N3.frac (235140544831250000000) (274270309640422172181) := by simp only [q11EdgeS005G013082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (274270309640422172181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 274270309640422172181 ≤ (235140544831250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (274270309640422172181 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 274270309640422172181 ≤ (235140544831250000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (274270309640422172181 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 274270309640422172181 ≤ (235140544831250000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G013082F00AtanIndex]
theorem q11EdgeS005G013082F00AtanRatio_exact : (q11EdgeS005G013082F00AtanReduced - (q11EdgeS005G013082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082F00AtanReduced * ((q11EdgeS005G013082F00AtanIndex : Rat) / 4)) = q11EdgeS005G013082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G013082F00AtanReduced = N3.frac (235140544831250000000) (274270309640422172181) := by simp only [q11EdgeS005G013082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G013082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G013082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G013082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (274270309640422172181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1097081238561688688724 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((235140544831250000000 : Int) * 4 - (3 : Int) * 274270309640422172181) * (1097081238561688688724 : Int) = (117751250403733483457 : Int) * 274270309640422172181 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082F00AtanReduced - ((q11EdgeS005G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (117751250403733483457) (1097081238561688688724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (274270309640422172181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (91423436546807390727 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (235140544831250000000 : Int) * (3 : Int) * (91423436546807390727 : Int) = (58785136207812500000 : Int) * 274270309640422172181 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F00AtanReduced * ((q11EdgeS005G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (58785136207812500000) (91423436546807390727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (91423436546807390727 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (91423436546807390727 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 91423436546807390727 + (58785136207812500000 : Int) * 1) * (91423436546807390727 : Int) = (150208572754619890727 : Int) * 1 * 91423436546807390727 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082F00AtanReduced * ((q11EdgeS005G013082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (150208572754619890727) (91423436546807390727) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1097081238561688688724 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91423436546807390727 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1802502873055438688724 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (150208572754619890727 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (117751250403733483457 : Int) * 91423436546807390727 * (1802502873055438688724 : Int) = (117751250403733483457 : Int) * 1097081238561688688724 * (150208572754619890727 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082F00AtanReduced - ((q11EdgeS005G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082F00AtanReduced * ((q11EdgeS005G013082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (117751250403733483457) (1802502873055438688724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082F00AtanRatio = N3.frac (117751250403733483457) (1802502873055438688724) := by simp only [q11EdgeS005G013082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1802502873055438688724 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1802502873055438688724 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (117751250403733483457 : Int) * 1802502873055438688724 = (117751250403733483457 : Int) * 1802502873055438688724 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082F00AtanReduced - ((q11EdgeS005G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082F00AtanReduced * ((q11EdgeS005G013082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082F00AtanDown_exact : rdn q11EdgeS005G013082F00AtanRatio = q11EdgeS005G013082F00AtanDown := by
  have hBridge1 : q11EdgeS005G013082F00AtanRatio = N3.frac (117751250403733483457) (1802502873055438688724) := by simp only [q11EdgeS005G013082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1802502873055438688724 : Nat) := by decide +kernel
  have hInt3 : (71827274696 : Int) * 1802502873055438688724 ≤ (117751250403733483457 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (117751250403733483457 : Int) * 1099511627776 < ((71827274696 : Int)+1) * 1802502873055438688724 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082F00AtanRatio) = N3.frac (71827274696) 1099511627776 := root129_rdn_cert (71827274696 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71827274696 : Int) * 137438953472 = (8978409337 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082F00AtanRatio) = q11EdgeS005G013082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082F00AtanUp_exact : rup q11EdgeS005G013082F00AtanRatio = q11EdgeS005G013082F00AtanUp := by
  have hBridge1 : q11EdgeS005G013082F00AtanRatio = N3.frac (117751250403733483457) (1802502873055438688724) := by simp only [q11EdgeS005G013082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1802502873055438688724 : Nat) := by decide +kernel
  have hInt3 : ((71827274697 : Int)-1) * 1802502873055438688724 < (117751250403733483457 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (117751250403733483457 : Int) * 1099511627776 ≤ (71827274697 : Int) * 1802502873055438688724 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082F00AtanRatio) = N3.frac (71827274697) 1099511627776 := root129_rup_cert (71827274697 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082F00AtanUp = N3.frac (71827274697) (1099511627776) := by simp only [q11EdgeS005G013082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71827274697 : Int) * 1099511627776 = (71827274697 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082F00AtanRatio) = q11EdgeS005G013082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082F00AtanH0 : Rat := ((8321181258369764785376675264935275474824630139845931280988738069759765070813887328003811543909506946962144825456757 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G013082F00AtanH1 : Rat := ((146673155859113532780188706616389425682668882748347922846801530223136056611750138563679032187 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G013082F00AtanH2 : Rat := ((4656620037884490686071642540233929776966316886219138975381125877333397 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G013082F00AtanH3 : Rat := ((35207540769135696425764974787457871342154678495 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G013082F00AtanH4 : Rat := ((207058618738259830386503 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G013082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082F00AtanP1 : Rat := ((80611834222728779569 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G013082F00AtanP2 : Rat := ((6498267816752706860885748340296191825761 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G013082F00AtanP3 : Rat := ((523837287978962884658223569976027916469840765004061424677009 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G013082F00AtanP4 : Rat := ((42227484618243991394519063004068795802143638176541917276986479571127634583229121 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G013082F00AtanP5 : Rat := ((3404034989688714119082603291888104390383961575170382654672863911306686396826933665870334075430628849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G013082F00AtanP6 : Rat := ((274405504277154893104483843809744582793922475339103909224058411832858680818433024636827805520976068114177017659973186081 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G013082F00AtanH6_exact : hsum (-q11EdgeS005G013082F00AtanDown ^ 2) 6 0 = q11EdgeS005G013082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge8 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (-80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082F00AtanH5_exact : hsum (-q11EdgeS005G013082F00AtanDown ^ 2) 5 1 = q11EdgeS005G013082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge8 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (-80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-80611834222728779569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH6)) = q11EdgeS005G013082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F00AtanDown ^ 2) 5 0 q11EdgeS005G013082F00AtanH6 q11EdgeS005G013082F00AtanH5 q11EdgeS005G013082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0b3acd3c2e77c196 : q11EdgeS005G013082F00AtanH4 = N3.frac (207058618738259830386503) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanH4_exact : hsum (-q11EdgeS005G013082F00AtanDown ^ 2) 4 2 = q11EdgeS005G013082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge8 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (-80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F00AtanH4 = N3.frac (207058618738259830386503) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0b3acd3c2e77c196
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-80611834222728779569 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-80611834222728779569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH5) = N3.frac (-80611834222728779569) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-80611834222728779569 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207058618738259830386503 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH5)) = N3.frac (207058618738259830386503) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207058618738259830386503 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207058618738259830386503 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH5)) = q11EdgeS005G013082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F00AtanDown ^ 2) 4 1 q11EdgeS005G013082F00AtanH5 q11EdgeS005G013082F00AtanH4 q11EdgeS005G013082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c1e062fb47129968 : q11EdgeS005G013082F00AtanH3 = N3.frac (35207540769135696425764974787457871342154678495) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanH3_exact : hsum (-q11EdgeS005G013082F00AtanDown ^ 2) 3 3 = q11EdgeS005G013082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge8 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (-80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F00AtanH3 = N3.frac (35207540769135696425764974787457871342154678495) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c1e062fb47129968
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F00AtanH4 = N3.frac (207058618738259830386503) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0b3acd3c2e77c196
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-80611834222728779569 : Int) * (207058618738259830386503 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-16691375048115804346800422345304754759757207 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH4) = N3.frac (-16691375048115804346800422345304754759757207) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-16691375048115804346800422345304754759757207 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35207540769135696425764974787457871342154678495 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH4)) = N3.frac (35207540769135696425764974787457871342154678495) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35207540769135696425764974787457871342154678495 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35207540769135696425764974787457871342154678495 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH4)) = q11EdgeS005G013082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F00AtanDown ^ 2) 3 2 q11EdgeS005G013082F00AtanH4 q11EdgeS005G013082F00AtanH3 q11EdgeS005G013082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9ab993f8313aeb3e : q11EdgeS005G013082F00AtanH2 = N3.frac (4656620037884490686071642540233929776966316886219138975381125877333397) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanH2_exact : hsum (-q11EdgeS005G013082F00AtanDown ^ 2) 2 4 = q11EdgeS005G013082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge8 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (-80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F00AtanH2 = N3.frac (4656620037884490686071642540233929776966316886219138975381125877333397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9ab993f8313aeb3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F00AtanH3 = N3.frac (35207540769135696425764974787457871342154678495) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c1e062fb47129968
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-80611834222728779569 : Int) * (35207540769135696425764974787457871342154678495 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2838144439871531670883564718444247448263676997203041394014919668655 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH3) = N3.frac (-2838144439871531670883564718444247448263676997203041394014919668655) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2838144439871531670883564718444247448263676997203041394014919668655 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4656620037884490686071642540233929776966316886219138975381125877333397 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH3)) = N3.frac (4656620037884490686071642540233929776966316886219138975381125877333397) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4656620037884490686071642540233929776966316886219138975381125877333397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4656620037884490686071642540233929776966316886219138975381125877333397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH3)) = q11EdgeS005G013082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F00AtanDown ^ 2) 2 3 q11EdgeS005G013082F00AtanH3 q11EdgeS005G013082F00AtanH2 q11EdgeS005G013082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8358fa8ee74bb478 : q11EdgeS005G013082F00AtanH1 = N3.frac (146673155859113532780188706616389425682668882748347922846801530223136056611750138563679032187) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanH1_exact : hsum (-q11EdgeS005G013082F00AtanDown ^ 2) 1 5 = q11EdgeS005G013082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge8 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (-80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F00AtanH1 = N3.frac (146673155859113532780188706616389425682668882748347922846801530223136056611750138563679032187) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8358fa8ee74bb478
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F00AtanH2 = N3.frac (4656620037884490686071642540233929776966316886219138975381125877333397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9ab993f8313aeb3e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-80611834222728779569 : Int) * (4656620037884490686071642540233929776966316886219138975381125877333397 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-375378682532181572314716515662560318233991919411850245994858464633343464915729913934965893 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH2) = N3.frac (-375378682532181572314716515662560318233991919411850245994858464633343464915729913934965893) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-375378682532181572314716515662560318233991919411850245994858464633343464915729913934965893 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146673155859113532780188706616389425682668882748347922846801530223136056611750138563679032187 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH2)) = N3.frac (146673155859113532780188706616389425682668882748347922846801530223136056611750138563679032187) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146673155859113532780188706616389425682668882748347922846801530223136056611750138563679032187 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146673155859113532780188706616389425682668882748347922846801530223136056611750138563679032187 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH2)) = q11EdgeS005G013082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F00AtanDown ^ 2) 1 4 q11EdgeS005G013082F00AtanH2 q11EdgeS005G013082F00AtanH1 q11EdgeS005G013082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff5c94e8e6092bb5 : q11EdgeS005G013082F00AtanH0 = N3.frac (8321181258369764785376675264935275474824630139845931280988738069759765070813887328003811543909506946962144825456757) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanH0_exact : hsum (-q11EdgeS005G013082F00AtanDown ^ 2) 0 6 = q11EdgeS005G013082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge8 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (-80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F00AtanH0 = N3.frac (8321181258369764785376675264935275474824630139845931280988738069759765070813887328003811543909506946962144825456757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ff5c94e8e6092bb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F00AtanH1 = N3.frac (146673155859113532780188706616389425682668882748347922846801530223136056611750138563679032187) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8358fa8ee74bb478
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-80611834222728779569 : Int) * (146673155859113532780188706616389425682668882748347922846801530223136056611750138563679032187 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-11823592125039320491664209368778592228671652888612951460043463791957703736761766756346694199393974387645578987403 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH1) = N3.frac (-11823592125039320491664209368778592228671652888612951460043463791957703736761766756346694199393974387645578987403) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-11823592125039320491664209368778592228671652888612951460043463791957703736761766756346694199393974387645578987403 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8321181258369764785376675264935275474824630139845931280988738069759765070813887328003811543909506946962144825456757 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH1)) = N3.frac (8321181258369764785376675264935275474824630139845931280988738069759765070813887328003811543909506946962144825456757) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8321181258369764785376675264935275474824630139845931280988738069759765070813887328003811543909506946962144825456757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8321181258369764785376675264935275474824630139845931280988738069759765070813887328003811543909506946962144825456757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082F00AtanDown ^ 2)) * q11EdgeS005G013082F00AtanH1)) = q11EdgeS005G013082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F00AtanDown ^ 2) 0 5 q11EdgeS005G013082F00AtanH1 q11EdgeS005G013082F00AtanH0 q11EdgeS005G013082F00AtanH1_exact hBridge33
theorem q11EdgeS005G013082F00AtanP0_exact : (q11EdgeS005G013082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G013082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9d101ad687dea97f : q11EdgeS005G013082F00AtanP1 = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanP1_exact : (q11EdgeS005G013082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G013082F00AtanP1 = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9d101ad687dea97f
  have hBridge2 : q11EdgeS005G013082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge10 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (80611834222728779569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F00AtanP0 * (q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80611834222728779569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (80611834222728779569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F00AtanP0 * (q11EdgeS005G013082F00AtanDown ^ 2)) = q11EdgeS005G013082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00AtanDown ^ 2) 0 q11EdgeS005G013082F00AtanP0 q11EdgeS005G013082F00AtanP1 q11EdgeS005G013082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0c016de160f3ef82 : q11EdgeS005G013082F00AtanP2 = N3.frac (6498267816752706860885748340296191825761) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanP2_exact : (q11EdgeS005G013082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G013082F00AtanP2 = N3.frac (6498267816752706860885748340296191825761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0c016de160f3ef82
  have hBridge2 : q11EdgeS005G013082F00AtanP1 = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9d101ad687dea97f
  have hBridge3 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge10 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80611834222728779569 : Int) * (80611834222728779569 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (6498267816752706860885748340296191825761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F00AtanP1 * (q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (6498267816752706860885748340296191825761) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6498267816752706860885748340296191825761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (6498267816752706860885748340296191825761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F00AtanP1 * (q11EdgeS005G013082F00AtanDown ^ 2)) = q11EdgeS005G013082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00AtanDown ^ 2) 1 q11EdgeS005G013082F00AtanP1 q11EdgeS005G013082F00AtanP2 q11EdgeS005G013082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c97b027e2454ba21 : q11EdgeS005G013082F00AtanP3 = N3.frac (523837287978962884658223569976027916469840765004061424677009) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanP3_exact : (q11EdgeS005G013082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G013082F00AtanP3 = N3.frac (523837287978962884658223569976027916469840765004061424677009) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c97b027e2454ba21
  have hBridge2 : q11EdgeS005G013082F00AtanP2 = N3.frac (6498267816752706860885748340296191825761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0c016de160f3ef82
  have hBridge3 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge10 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6498267816752706860885748340296191825761 : Int) * (80611834222728779569 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (523837287978962884658223569976027916469840765004061424677009 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F00AtanP2 * (q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (523837287978962884658223569976027916469840765004061424677009) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (523837287978962884658223569976027916469840765004061424677009 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (523837287978962884658223569976027916469840765004061424677009 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F00AtanP2 * (q11EdgeS005G013082F00AtanDown ^ 2)) = q11EdgeS005G013082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00AtanDown ^ 2) 2 q11EdgeS005G013082F00AtanP2 q11EdgeS005G013082F00AtanP3 q11EdgeS005G013082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_708f6739bb4cb915 : q11EdgeS005G013082F00AtanP4 = N3.frac (42227484618243991394519063004068795802143638176541917276986479571127634583229121) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanP4_exact : (q11EdgeS005G013082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G013082F00AtanP4 = N3.frac (42227484618243991394519063004068795802143638176541917276986479571127634583229121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_708f6739bb4cb915
  have hBridge2 : q11EdgeS005G013082F00AtanP3 = N3.frac (523837287978962884658223569976027916469840765004061424677009) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c97b027e2454ba21
  have hBridge3 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge10 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (523837287978962884658223569976027916469840765004061424677009 : Int) * (80611834222728779569 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (42227484618243991394519063004068795802143638176541917276986479571127634583229121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F00AtanP3 * (q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (42227484618243991394519063004068795802143638176541917276986479571127634583229121) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42227484618243991394519063004068795802143638176541917276986479571127634583229121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (42227484618243991394519063004068795802143638176541917276986479571127634583229121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F00AtanP3 * (q11EdgeS005G013082F00AtanDown ^ 2)) = q11EdgeS005G013082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00AtanDown ^ 2) 3 q11EdgeS005G013082F00AtanP3 q11EdgeS005G013082F00AtanP4 q11EdgeS005G013082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_34b6c63f31162613 : q11EdgeS005G013082F00AtanP5 = N3.frac (3404034989688714119082603291888104390383961575170382654672863911306686396826933665870334075430628849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanP5_exact : (q11EdgeS005G013082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G013082F00AtanP5 = N3.frac (3404034989688714119082603291888104390383961575170382654672863911306686396826933665870334075430628849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_34b6c63f31162613
  have hBridge2 : q11EdgeS005G013082F00AtanP4 = N3.frac (42227484618243991394519063004068795802143638176541917276986479571127634583229121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_708f6739bb4cb915
  have hBridge3 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge10 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42227484618243991394519063004068795802143638176541917276986479571127634583229121 : Int) * (80611834222728779569 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (3404034989688714119082603291888104390383961575170382654672863911306686396826933665870334075430628849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F00AtanP4 * (q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (3404034989688714119082603291888104390383961575170382654672863911306686396826933665870334075430628849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3404034989688714119082603291888104390383961575170382654672863911306686396826933665870334075430628849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (3404034989688714119082603291888104390383961575170382654672863911306686396826933665870334075430628849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F00AtanP4 * (q11EdgeS005G013082F00AtanDown ^ 2)) = q11EdgeS005G013082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00AtanDown ^ 2) 4 q11EdgeS005G013082F00AtanP4 q11EdgeS005G013082F00AtanP5 q11EdgeS005G013082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8248c9a49e412e71 : q11EdgeS005G013082F00AtanP6 = N3.frac (274405504277154893104483843809744582793922475339103909224058411832858680818433024636827805520976068114177017659973186081) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanP6_exact : (q11EdgeS005G013082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G013082F00AtanP6 = N3.frac (274405504277154893104483843809744582793922475339103909224058411832858680818433024636827805520976068114177017659973186081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8248c9a49e412e71
  have hBridge2 : q11EdgeS005G013082F00AtanP5 = N3.frac (3404034989688714119082603291888104390383961575170382654672863911306686396826933665870334075430628849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_34b6c63f31162613
  have hBridge3 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8978409337 : Int) * (8978409337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80611834222728779569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F00AtanDown ^ 2) = (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanDown) := pow_two q11EdgeS005G013082F00AtanDown
  have hBridge10 : (q11EdgeS005G013082F00AtanDown ^ 2) = N3.frac (80611834222728779569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3404034989688714119082603291888104390383961575170382654672863911306686396826933665870334075430628849 : Int) * (80611834222728779569 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (274405504277154893104483843809744582793922475339103909224058411832858680818433024636827805520976068114177017659973186081 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F00AtanP5 * (q11EdgeS005G013082F00AtanDown ^ 2)) = N3.frac (274405504277154893104483843809744582793922475339103909224058411832858680818433024636827805520976068114177017659973186081) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (274405504277154893104483843809744582793922475339103909224058411832858680818433024636827805520976068114177017659973186081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (274405504277154893104483843809744582793922475339103909224058411832858680818433024636827805520976068114177017659973186081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F00AtanP5 * (q11EdgeS005G013082F00AtanDown ^ 2)) = q11EdgeS005G013082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F00AtanDown ^ 2) 5 q11EdgeS005G013082F00AtanP5 q11EdgeS005G013082F00AtanP6 q11EdgeS005G013082F00AtanP5_exact hBridge19
def q11EdgeS005G013082F00AtanSeries : QI := ⟨((18346254562371783593776163927697293563374410802242968808023001092549342320042339173791505220758367678742758842275466569635237688815501521878726209823 : Rat) / (45045 * 2 ^ 481)), ((18346254562627585435639194562025930309861440624474446783843582093998685377661168063379165448367710935579998738005577216644620628730254937993820507873 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G013082F00AtanShifted : QI := ⟨((19008963561666698552232041638007381881297783129914085198090718072822959518547886510438899556263895158889525754734235366850332990952781015572614373570247087600636143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((19008963561691093716926281155336274063324855837725778802398414625874148016911355666711817300667697643550044236232486389064380589614154243528598985670747869768380177 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G013082F00AtanPositive : QI := ⟨((23121328457701882882217028690531857418894745645089138592841816657863622618040641337040160504009250921855205057453457267555237997995961285362263660512001841935356143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((23121328457726278047045373092436578029249935768535019109917348449692299467740065851099566657431699973248434556953736751073849504387783962216874079482461063750414097 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G013082F00AtanValue : QI := ⟨((473923257331 : Rat) / 549755813888), ((118480814333 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a7098ca9743fd71f : q11EdgeS005G013082F00AtanSeries.lo = N3.frac (18346254562371783593776163927697293563374410802242968808023001092549342320042339173791505220758367678742758842275466569635237688815501521878726209823) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0054eff17bb90d72 : q11EdgeS005G013082F00AtanSeries.hi = N3.frac (18346254562627585435639194562025930309861440624474446783843582093998685377661168063379165448367710935579998738005577216644620628730254937993820507873) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanSeries_exact : atser q11EdgeS005G013082F00AtanRatio = q11EdgeS005G013082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082F00AtanRatio q11EdgeS005G013082F00AtanDown q11EdgeS005G013082F00AtanUp q11EdgeS005G013082F00AtanH0 q11EdgeS005G013082F00AtanP6 q11EdgeS005G013082F00AtanSeries
    q11EdgeS005G013082F00AtanDown_exact q11EdgeS005G013082F00AtanUp_exact q11EdgeS005G013082F00AtanH0_exact q11EdgeS005G013082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F00AtanDown = N3.frac (8978409337) (137438953472) := by simp only [q11EdgeS005G013082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082F00AtanUp = N3.frac (71827274697) (1099511627776) := by simp only [q11EdgeS005G013082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082F00AtanH0 = N3.frac (8321181258369764785376675264935275474824630139845931280988738069759765070813887328003811543909506946962144825456757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ff5c94e8e6092bb5
  have hBridge7 : q11EdgeS005G013082F00AtanP6 = N3.frac (274405504277154893104483843809744582793922475339103909224058411832858680818433024636827805520976068114177017659973186081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8248c9a49e412e71
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (8978409337 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G013082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8978409337 : Int) * (8321181258369764785376675264935275474824630139845931280988738069759765070813887328003811543909506946962144825456757 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (74710971505016505547519742260711826023832567685164325154689656477378432058721872175015403137425502655671284886427182338540109 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanH0) = N3.frac (74710971505016505547519742260711826023832567685164325154689656477378432058721872175015403137425502655671284886427182338540109) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8978409337 : Int) * (274405504277154893104483843809744582793922475339103909224058411832858680818433024636827805520976068114177017659973186081 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2463724941726200928044534659827060413742123099438762779790486469833529663261721870108445803150751679309874917429117145079288838297 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanP6) = N3.frac (2463724941726200928044534659827060413742123099438762779790486469833529663261721870108445803150751679309874917429117145079288838297) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2463724941726200928044534659827060413742123099438762779790486469833529663261721870108445803150751679309874917429117145079288838297 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2463724941726200928044534659827060413742123099438762779790486469833529663261721870108445803150751679309874917429117145079288838297 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanP6) / (13 : Rat)) = N3.frac (2463724941726200928044534659827060413742123099438762779790486469833529663261721870108445803150751679309874917429117145079288838297) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((74710971505016505547519742260711826023832567685164325154689656477378432058721872175015403137425502655671284886427182338540109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2463724941726200928044534659827060413742123099438762779790486469833529663261721870108445803150751679309874917429117145079288838297 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18346254562371783593776163927697293563374410802242968808023001092549342320042339173791505220758367678742758842275466569635237688815501521878726209823 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanH0) - ((q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanP6) / (13 : Rat))) = N3.frac (18346254562371783593776163927697293563374410802242968808023001092549342320042339173791505220758367678742758842275466569635237688815501521878726209823) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((74710971505016505547519742260711826023832567685164325154689656477378432058721872175015403137425502655671284886427182338540109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2463724941726200928044534659827060413742123099438762779790486469833529663261721870108445803150751679309874917429117145079288838297 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18346254562371800667390010090269724911999603403771636040936080203175406268113575120152071624490927530272174676984604187068415472597316921350375608033 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanH0) + ((q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanP6) / (13 : Rat))) = N3.frac (18346254562371800667390010090269724911999603403771636040936080203175406268113575120152071624490927530272174676984604187068415472597316921350375608033) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((71827274697 : Int) * 137438953472 - (8978409337 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G013082F00AtanUp - q11EdgeS005G013082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18346254562371800667390010090269724911999603403771636040936080203175406268113575120152071624490927530272174676984604187068415472597316921350375608033 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18346254562627585435639194562025930309861440624474446783843582093998685377661168063379165448367710935579998738005577216644620628730254937993820507873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanH0) + ((q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G013082F00AtanUp - q11EdgeS005G013082F00AtanDown)) = N3.frac (18346254562627585435639194562025930309861440624474446783843582093998685377661168063379165448367710935579998738005577216644620628730254937993820507873) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G013082F00AtanSeries.lo = N3.frac (18346254562371783593776163927697293563374410802242968808023001092549342320042339173791505220758367678742758842275466569635237688815501521878726209823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a7098ca9743fd71f
  have hBridge52 : q11EdgeS005G013082F00AtanSeries.hi = N3.frac (18346254562627585435639194562025930309861440624474446783843582093998685377661168063379165448367710935579998738005577216644620628730254937993820507873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0054eff17bb90d72
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18346254562371783593776163927697293563374410802242968808023001092549342320042339173791505220758367678742758842275466569635237688815501521878726209823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18346254562371783593776163927697293563374410802242968808023001092549342320042339173791505220758367678742758842275466569635237688815501521878726209823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanH0) - ((q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanP6) / (13 : Rat))) = q11EdgeS005G013082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18346254562627585435639194562025930309861440624474446783843582093998685377661168063379165448367710935579998738005577216644620628730254937993820507873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18346254562627585435639194562025930309861440624474446783843582093998685377661168063379165448367710935579998738005577216644620628730254937993820507873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanH0) + ((q11EdgeS005G013082F00AtanDown * q11EdgeS005G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G013082F00AtanUp - q11EdgeS005G013082F00AtanDown)) = q11EdgeS005G013082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_18b03dd66b352afe : q11EdgeS005G013082F00AtanShifted.lo = N3.frac (19008963561666698552232041638007381881297783129914085198090718072822959518547886510438899556263895158889525754734235366850332990952781015572614373570247087600636143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df4c232e3b2d527e : q11EdgeS005G013082F00AtanShifted.hi = N3.frac (19008963561691093716926281155336274063324855837725778802398414625874148016911355666711817300667697643550044236232486389064380589614154243528598985670747869768380177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanShifted_exact : atanS q11EdgeS005G013082F00AtanReduced = q11EdgeS005G013082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082F00AtanReduced q11EdgeS005G013082F00AtanRatio q11EdgeS005G013082F00AtanIndex q11EdgeS005G013082F00AtanSeries q11EdgeS005G013082F00AtanShifted
    q11EdgeS005G013082F00AtanIndex_exact q11EdgeS005G013082F00AtanRatio_exact q11EdgeS005G013082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082F00AtanSeries.lo = N3.frac (18346254562371783593776163927697293563374410802242968808023001092549342320042339173791505220758367678742758842275466569635237688815501521878726209823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a7098ca9743fd71f
  have hBridge9 : q11EdgeS005G013082F00AtanSeries.hi = N3.frac (18346254562627585435639194562025930309861440624474446783843582093998685377661168063379165448367710935579998738005577216644620628730254937993820507873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0054eff17bb90d72
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (18346254562371783593776163927697293563374410802242968808023001092549342320042339173791505220758367678742758842275466569635237688815501521878726209823 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (19008963561666698552232041638007381881297783129914085198090718072822959518547886510438899556263895158889525754734235366850332990952781015572614373570247087600636143 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G013082F00AtanSeries.lo) = N3.frac (19008963561666698552232041638007381881297783129914085198090718072822959518547886510438899556263895158889525754734235366850332990952781015572614373570247087600636143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (18346254562627585435639194562025930309861440624474446783843582093998685377661168063379165448367710935579998738005577216644620628730254937993820507873 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (19008963561691093716926281155336274063324855837725778802398414625874148016911355666711817300667697643550044236232486389064380589614154243528598985670747869768380177 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G013082F00AtanSeries.hi) = N3.frac (19008963561691093716926281155336274063324855837725778802398414625874148016911355666711817300667697643550044236232486389064380589614154243528598985670747869768380177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082F00AtanShifted.lo = N3.frac (19008963561666698552232041638007381881297783129914085198090718072822959518547886510438899556263895158889525754734235366850332990952781015572614373570247087600636143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18b03dd66b352afe
  have hBridge21 : q11EdgeS005G013082F00AtanShifted.hi = N3.frac (19008963561691093716926281155336274063324855837725778802398414625874148016911355666711817300667697643550044236232486389064380589614154243528598985670747869768380177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_df4c232e3b2d527e
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (19008963561666698552232041638007381881297783129914085198090718072822959518547886510438899556263895158889525754734235366850332990952781015572614373570247087600636143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (19008963561666698552232041638007381881297783129914085198090718072822959518547886510438899556263895158889525754734235366850332990952781015572614373570247087600636143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G013082F00AtanSeries.lo) = q11EdgeS005G013082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (19008963561691093716926281155336274063324855837725778802398414625874148016911355666711817300667697643550044236232486389064380589614154243528598985670747869768380177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (19008963561691093716926281155336274063324855837725778802398414625874148016911355666711817300667697643550044236232486389064380589614154243528598985670747869768380177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G013082F00AtanSeries.hi) = q11EdgeS005G013082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bfe678f336ef34de : q11EdgeS005G013082F00AtanPositive.lo = N3.frac (23121328457701882882217028690531857418894745645089138592841816657863622618040641337040160504009250921855205057453457267555237997995961285362263660512001841935356143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fd8c0b2d9efddba : q11EdgeS005G013082F00AtanPositive.hi = N3.frac (23121328457726278047045373092436578029249935768535019109917348449692299467740065851099566657431699973248434556953736751073849504387783962216874079482461063750414097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F00AtanPositive_exact : atanP q11EdgeS005G013082F00AtanMagnitude = q11EdgeS005G013082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082F00AtanMagnitude q11EdgeS005G013082F00AtanReduced q11EdgeS005G013082F00AtanShifted q11EdgeS005G013082F00AtanPositive
    q11EdgeS005G013082F00AtanReduced_exact q11EdgeS005G013082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F00AtanMagnitude = N3.frac (274270309640422172181) (235140544831250000000) := by simp only [q11EdgeS005G013082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 235140544831250000000 < (274270309640422172181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G013082F00AtanShifted.lo = N3.frac (19008963561666698552232041638007381881297783129914085198090718072822959518547886510438899556263895158889525754734235366850332990952781015572614373570247087600636143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18b03dd66b352afe
  have hBridge24 : q11EdgeS005G013082F00AtanShifted.hi = N3.frac (19008963561691093716926281155336274063324855837725778802398414625874148016911355666711817300667697643550044236232486389064380589614154243528598985670747869768380177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_df4c232e3b2d527e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (19008963561691093716926281155336274063324855837725778802398414625874148016911355666711817300667697643550044236232486389064380589614154243528598985670747869768380177 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (23121328457701882882217028690531857418894745645089138592841816657863622618040641337040160504009250921855205057453457267555237997995961285362263660512001841935356143 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082F00AtanShifted.hi) = N3.frac (23121328457701882882217028690531857418894745645089138592841816657863622618040641337040160504009250921855205057453457267555237997995961285362263660512001841935356143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (19008963561666698552232041638007381881297783129914085198090718072822959518547886510438899556263895158889525754734235366850332990952781015572614373570247087600636143 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (23121328457726278047045373092436578029249935768535019109917348449692299467740065851099566657431699973248434556953736751073849504387783962216874079482461063750414097 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082F00AtanShifted.lo) = N3.frac (23121328457726278047045373092436578029249935768535019109917348449692299467740065851099566657431699973248434556953736751073849504387783962216874079482461063750414097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G013082F00AtanPositive.lo = N3.frac (23121328457701882882217028690531857418894745645089138592841816657863622618040641337040160504009250921855205057453457267555237997995961285362263660512001841935356143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bfe678f336ef34de
  have hBridge46 : q11EdgeS005G013082F00AtanPositive.hi = N3.frac (23121328457726278047045373092436578029249935768535019109917348449692299467740065851099566657431699973248434556953736751073849504387783962216874079482461063750414097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3fd8c0b2d9efddba
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (23121328457701882882217028690531857418894745645089138592841816657863622618040641337040160504009250921855205057453457267555237997995961285362263660512001841935356143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (23121328457701882882217028690531857418894745645089138592841816657863622618040641337040160504009250921855205057453457267555237997995961285362263660512001841935356143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082F00AtanShifted.hi) = q11EdgeS005G013082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (23121328457726278047045373092436578029249935768535019109917348449692299467740065851099566657431699973248434556953736751073849504387783962216874079482461063750414097 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (23121328457726278047045373092436578029249935768535019109917348449692299467740065851099566657431699973248434556953736751073849504387783962216874079482461063750414097 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082F00AtanShifted.lo) = q11EdgeS005G013082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G013082F00AtanValue_exact : atanI q11EdgeS005G013082F00AtanArgument = q11EdgeS005G013082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082F00AtanArgument q11EdgeS005G013082F00AtanMagnitude q11EdgeS005G013082F00AtanPositive q11EdgeS005G013082F00AtanValue
    q11EdgeS005G013082F00AtanMagnitude_exact q11EdgeS005G013082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F00AtanArgument = N3.frac (274270309640422172181) (235140544831250000000) := by simp only [q11EdgeS005G013082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 235140544831250000000 ≤ (274270309640422172181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G013082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082F00AtanPositive.lo = N3.frac (23121328457701882882217028690531857418894745645089138592841816657863622618040641337040160504009250921855205057453457267555237997995961285362263660512001841935356143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bfe678f336ef34de
  have hBridge10 : q11EdgeS005G013082F00AtanPositive.hi = N3.frac (23121328457726278047045373092436578029249935768535019109917348449692299467740065851099566657431699973248434556953736751073849504387783962216874079482461063750414097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3fd8c0b2d9efddba
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (947846514662 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (23121328457701882882217028690531857418894745645089138592841816657863622618040641337040160504009250921855205057453457267555237997995961285362263660512001841935356143 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1593203545883670279397581584411952264069242815204470778935446500909051009512845713792876519918363269824659740287762568098320242864642774304390810653690956211027968 rfl
  have hInt13 : (23121328457701882882217028690531857418894745645089138592841816657863622618040641337040160504009250921855205057453457267555237997995961285362263660512001841935356143 : Int) * 1099511627776 < ((947846514662 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25227773369282015386225901542425430289497804940293199488255625056388630794216467632749327080487328991088121805802127211626841131127045155158393189346309043788972031 rfl
  have hBridge14 : (rdn q11EdgeS005G013082F00AtanPositive.lo) = N3.frac (947846514662) 1099511627776 := root129_rdn_cert (947846514662 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((947846514664 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (23121328457726278047045373092436578029249935768535019109917348449692299467740065851099566657431699973248434556953736751073849504387783962216874079482461063750414097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1594994020994761575170611607705903870440664631029324086130833672913312989678989680678422797309518670005951684682974172609538752835296297380575846758311186527158271 rfl
  have hInt17 : (23121328457726278047045373092436578029249935768535019109917348449692299467740065851099566657431699973248434556953736751073849504387783962216874079482461063750414097 : Int) * 1099511627776 ≤ (947846514664 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25225982894170924090452871519131478683126383124468346181060237884384368814050323665863780803096173590906829861406915607115622621156391632082208153241688813472841728 rfl
  have hBridge18 : (rup q11EdgeS005G013082F00AtanPositive.hi) = N3.frac (947846514664) 1099511627776 := root129_rup_cert (947846514664 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G013082F00AtanValue.lo = N3.frac (473923257331) (549755813888) := by simp only [q11EdgeS005G013082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G013082F00AtanValue.hi = N3.frac (118480814333) (137438953472) := by simp only [q11EdgeS005G013082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (947846514662 : Int) * 549755813888 = (473923257331 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G013082F00AtanPositive.lo) = q11EdgeS005G013082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (947846514664 : Int) * 137438953472 = (118480814333 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G013082F00AtanPositive.hi) = q11EdgeS005G013082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G013082F00 : EV := ⟨⟨((377899673869 : Rat) / 1099511627776), ((377899674051 : Rat) / 1099511627776)⟩, ⟨((1160969310313 : Rat) / 2199023255552), ((580484655295 : Rat) / 1099511627776)⟩, ⟨((473923257331 : Rat) / 549755813888), ((118480814333 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G013082F00AtU_exact : edge q11EdgeS005G013082F00U q11EdgeS005G013082Y = q11EdgeS005G013082F00 := by
  refine q11Edge082_exact q11EdgeS005G013082F00U q11EdgeS005G013082Y q11EdgeS005G013082F00LogArgument q11EdgeS005G013082F00AtanArgument q11EdgeS005G013082F00LogValue q11EdgeS005G013082F00AtanValue q11EdgeS005G013082F00
    q11EdgeS005G013082F00LogArgument_exact q11EdgeS005G013082F00AtanArgument_exact q11EdgeS005G013082F00LogValue_exact q11EdgeS005G013082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F00U = N3.frac (274270309640422172181) (213081574157867845000) := by simp only [q11EdgeS005G013082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (213081574157867845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 213081574157867845000 ≤ (274270309640422172181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G013082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082F00LogValue.lo = N3.frac (1160969310313) (1099511627776) := by simp only [q11EdgeS005G013082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082F00LogValue.hi = N3.frac (580484655295) (549755813888) := by simp only [q11EdgeS005G013082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1160969310313 : Int) * (2199023255552 : Int) = (1160969310313 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.lo) = N3.frac (1160969310313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (580484655295 : Int) * (1099511627776 : Int) = (580484655295 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.hi) = N3.frac (580484655295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082F00AtanValue.lo = N3.frac (473923257331) (549755813888) := by simp only [q11EdgeS005G013082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082F00AtanValue.hi = N3.frac (118480814333) (137438953472) := by simp only [q11EdgeS005G013082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1160969310313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1038053945239 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.lo) - (1 : Rat)) = N3.frac (-1038053945239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (274270309640422172181 : Int) * (-1038053945239 : Int) * (468571336902779461306878525440000 : Int) = (-284707376984162371302017203196259 : Int) * 213081574157867845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.lo) - (1 : Rat))) = N3.frac (-284707376984162371302017203196259) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (473923257331 : Int) * (1464285427821185816583995392 : Int) = (1392982161712650446504921875 : Int) * 42616314831573569 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082F00AtanValue.lo) = N3.frac (1392982161712650446504921875) (1464285427821185816583995392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-284707376984162371302017203196259 : Int) * 1464285427821185816583995392 + (1392982161712650446504921875 : Int) * 468571336902779461306878525440000) * (468571336902779461306878525440000 : Int) = (161046914763885771579557796803741 : Int) * 468571336902779461306878525440000 * 1464285427821185816583995392 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F00AtanValue.lo)) = N3.frac (161046914763885771579557796803741) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((580484655295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-519026972481 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.hi) - (1 : Rat)) = N3.frac (-519026972481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (274270309640422172181 : Int) * (-519026972481 : Int) * (234285668451389730653439262720000 : Int) = (-142353688454094747765810130751061 : Int) * 213081574157867845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.hi) - (1 : Rat))) = N3.frac (-142353688454094747765810130751061) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (366071356955296454145998848 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (118480814333 : Int) * (366071356955296454145998848 : Int) = (348245540428897425828828125 : Int) * 42616314831573569 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082F00AtanValue.hi) = N3.frac (348245540428897425828828125) (366071356955296454145998848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (366071356955296454145998848 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-142353688454094747765810130751061 : Int) * 366071356955296454145998848 + (348245540428897425828828125 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (80523457420399604764639869248939 : Int) * 234285668451389730653439262720000 * 366071356955296454145998848 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F00AtanValue.hi)) = N3.frac (80523457420399604764639869248939) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468571336902779461306878525440000 : Nat) := by decide +kernel
  have hInt79 : (377899673869 : Int) * 468571336902779461306878525440000 ≤ (161046914763885771579557796803741 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (161046914763885771579557796803741 : Int) * 1099511627776 < ((377899673869 : Int)+1) * 468571336902779461306878525440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F00AtanValue.lo))) = N3.frac (377899673869) 1099511627776 := root129_rdn_cert (377899673869 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt83 : ((377899674051 : Int)-1) * 234285668451389730653439262720000 < (80523457420399604764639869248939 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (80523457420399604764639869248939 : Int) * 1099511627776 ≤ (377899674051 : Int) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F00AtanValue.hi))) = N3.frac (377899674051) 1099511627776 := root129_rup_cert (377899674051 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082F00.g.lo = N3.frac (377899673869) (1099511627776) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (377899673869 : Int) * 1099511627776 = (377899673869 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F00AtanValue.lo))) = q11EdgeS005G013082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082F00.g.hi = N3.frac (377899674051) (1099511627776) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (377899674051 : Int) * 1099511627776 = (377899674051 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F00AtanValue.hi))) = q11EdgeS005G013082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082F00.l.lo = N3.frac (1160969310313) (2199023255552) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1160969310313 : Int) * 2199023255552 = (1160969310313 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.lo) = q11EdgeS005G013082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082F00.l.hi = N3.frac (580484655295) (1099511627776) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (580484655295 : Int) * 1099511627776 = (580484655295 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F00LogValue.hi) = q11EdgeS005G013082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082F00.a.lo = N3.frac (473923257331) (549755813888) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (473923257331 : Int) * 549755813888 = (473923257331 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082F00AtanValue.lo = q11EdgeS005G013082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082F00.a.hi = N3.frac (118480814333) (137438953472) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (118480814333 : Int) * 137438953472 = (118480814333 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082F00AtanValue.hi = q11EdgeS005G013082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082F00_exact : edge (q11EdgeS005G013082X + frequencyEdge 0) q11EdgeS005G013082Y = q11EdgeS005G013082F00 := by
  rw [q11EdgeS005G013082F00U_exact]
  exact q11EdgeS005G013082F00AtU_exact

end Li2Lean.P0.Q11Data
end
