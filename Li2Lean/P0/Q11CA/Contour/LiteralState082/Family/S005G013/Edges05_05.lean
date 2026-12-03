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

def q11EdgeS005G013082P05U : Rat := ((-9358427413323057347 : Rat) / 106540787078933922500)
def q11EdgeS005G013082P05LogArgument : Rat := ((13910349119534709262777516697671450678409 : Rat) / 11350939311398733454524579121236006250000)
def q11EdgeS005G013082P05AtanArgument : Rat := ((-9358427413323057347 : Rat) / 117570272415625000000)
theorem q11EdgeS005G013082P05U_exact : q11EdgeS005G013082X - pinnedEdge 5 = q11EdgeS005G013082P05U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 32 - (28 : Int) * 213081574157867845000) * (106540787078933922500 : Int) = (-9358427413323057347 : Int) * 213081574157867845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X - pinnedEdge 5) = N3.frac (-9358427413323057347) (106540787078933922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082P05U = N3.frac (-9358427413323057347) (106540787078933922500) := by simp only [q11EdgeS005G013082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-9358427413323057347 : Int) * 106540787078933922500 = (-9358427413323057347 : Int) * 106540787078933922500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X - pinnedEdge 5) = q11EdgeS005G013082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082P05LogArgument_exact : q11EdgeS005G013082P05U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082P05LogArgument := by
  have hBridge1 : q11EdgeS005G013082P05U = N3.frac (-9358427413323057347) (106540787078933922500) := by simp only [q11EdgeS005G013082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9358427413323057347 : Int) * (-9358427413323057347 : Int) * (11350939311398733454524579121236006250000 : Int) = (87580163650436490033376072671450678409 : Int) * 106540787078933922500 * 106540787078933922500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P05U * q11EdgeS005G013082P05U) = N3.frac (87580163650436490033376072671450678409) (11350939311398733454524579121236006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05U ^ 2) = (q11EdgeS005G013082P05U * q11EdgeS005G013082P05U) := pow_two q11EdgeS005G013082P05U
  have hBridge8 : (q11EdgeS005G013082P05U ^ 2) = N3.frac (87580163650436490033376072671450678409) (11350939311398733454524579121236006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47028108966250000 : Int) * (47028108966250000 : Int) * (1816150289823797352723932659397761 : Int) = (2211643032941483643639062500000000 : Int) * 42616314831573569 * 42616314831573569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G013082Y * q11EdgeS005G013082Y) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G013082Y ^ 2) = (q11EdgeS005G013082Y * q11EdgeS005G013082Y) := pow_two q11EdgeS005G013082Y
  have hBridge16 : (q11EdgeS005G013082Y ^ 2) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := hBridge15.trans hBridge14
  have hInt17 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((87580163650436490033376072671450678409 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 11350939311398733454524579121236006250000) * (11350939311398733454524579121236006250000 : Int) = (13910349119534709262777516697671450678409 : Int) * 11350939311398733454524579121236006250000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082P05U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (13910349119534709262777516697671450678409) (11350939311398733454524579121236006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082P05LogArgument = N3.frac (13910349119534709262777516697671450678409) (11350939311398733454524579121236006250000) := by simp only [q11EdgeS005G013082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13910349119534709262777516697671450678409 : Int) * 11350939311398733454524579121236006250000 = (13910349119534709262777516697671450678409 : Int) * 11350939311398733454524579121236006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082P05U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082P05AtanArgument_exact : q11EdgeS005G013082P05U / q11EdgeS005G013082Y = q11EdgeS005G013082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G013082P05U = N3.frac (-9358427413323057347) (106540787078933922500) := by simp only [q11EdgeS005G013082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9358427413323057347 : Int) * 42616314831573569 * (117570272415625000000 : Int) = (-9358427413323057347 : Int) * 106540787078933922500 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P05U / q11EdgeS005G013082Y) = N3.frac (-9358427413323057347) (117570272415625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082P05AtanArgument = N3.frac (-9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-9358427413323057347 : Int) * 117570272415625000000 = (-9358427413323057347 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P05U / q11EdgeS005G013082Y) = q11EdgeS005G013082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082P05LogK : Int := 0
def q11EdgeS005G013082P05LogDown : Rat := ((336857377697 : Rat) / 274877906944)
def q11EdgeS005G013082P05LogUp : Rat := ((1347429510789 : Rat) / 1099511627776)
def q11EdgeS005G013082P05LogY : Rat := ((61979470753 : Rat) / 611735284641)
theorem q11EdgeS005G013082P05LogK_exact : logRed q11EdgeS005G013082P05LogArgument = q11EdgeS005G013082P05LogK := by
  have hBridge1 : q11EdgeS005G013082P05LogArgument = N3.frac (13910349119534709262777516697671450678409) (11350939311398733454524579121236006250000) := by simp only [q11EdgeS005G013082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11350939311398733454524579121236006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1168356314326280501891346947200461662489 : Int) * 13910349119534709262777516697671450678409 + (-1431797297336504851918161868708557884646 : Int) * 11350939311398733454524579121236006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082P05LogArgument.num = (13910349119534709262777516697671450678409 : Int) ∧ q11EdgeS005G013082P05LogArgument.den = (11350939311398733454524579121236006250000 : Nat) := N3.canonical hInt2 (1168356314326280501891346947200461662489) (-1431797297336504851918161868708557884646) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 13910349119534709262777516697671450678409 := by decide +kernel
  have hInt6 : (13910349119534709262777516697671450678409 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 13910349119534709262777516697671450678409 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 11350939311398733454524579121236006250000 := by decide +kernel
  have hInt9 : (11350939311398733454524579121236006250000 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 11350939311398733454524579121236006250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13910349119534709262777516697671450678409 : Int) * 1 * (11350939311398733454524579121236006250000 : Int) = (13910349119534709262777516697671450678409 : Int) * 11350939311398733454524579121236006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P05LogArgument / pow2z (0 : Int)) = N3.frac (13910349119534709262777516697671450678409) (11350939311398733454524579121236006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (11350939311398733454524579121236006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (13910349119534709262777516697671450678409 : Int) * 3 ≤ (4 : Int) * 11350939311398733454524579121236006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G013082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (11350939311398733454524579121236006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 11350939311398733454524579121236006250000 ≤ (13910349119534709262777516697671450678409 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G013082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 133 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13910349119534709262777516697671450678409 : Int) - (Nat.log2 11350939311398733454524579121236006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G013082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G013082P05LogDown_exact : rdn (q11EdgeS005G013082P05LogArgument / pow2z q11EdgeS005G013082P05LogK) = q11EdgeS005G013082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P05LogArgument = N3.frac (13910349119534709262777516697671450678409) (11350939311398733454524579121236006250000) := by simp only [q11EdgeS005G013082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13910349119534709262777516697671450678409 : Int) * 1 * (11350939311398733454524579121236006250000 : Int) = (13910349119534709262777516697671450678409 : Int) * 11350939311398733454524579121236006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P05LogArgument / pow2z q11EdgeS005G013082P05LogK) = N3.frac (13910349119534709262777516697671450678409) (11350939311398733454524579121236006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11350939311398733454524579121236006250000 : Nat) := by decide +kernel
  have hInt17 : (1347429510788 : Int) * 11350939311398733454524579121236006250000 ≤ (13910349119534709262777516697671450678409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13910349119534709262777516697671450678409 : Int) * 1099511627776 < ((1347429510788 : Int)+1) * 11350939311398733454524579121236006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082P05LogArgument / pow2z q11EdgeS005G013082P05LogK)) = N3.frac (1347429510788) 1099511627776 := root129_rdn_cert (1347429510788 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P05LogDown = N3.frac (336857377697) (274877906944) := by simp only [q11EdgeS005G013082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1347429510788 : Int) * 274877906944 = (336857377697 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082P05LogArgument / pow2z q11EdgeS005G013082P05LogK)) = q11EdgeS005G013082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P05LogUp_exact : rup (q11EdgeS005G013082P05LogArgument / pow2z q11EdgeS005G013082P05LogK) = q11EdgeS005G013082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P05LogArgument = N3.frac (13910349119534709262777516697671450678409) (11350939311398733454524579121236006250000) := by simp only [q11EdgeS005G013082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13910349119534709262777516697671450678409 : Int) * 1 * (11350939311398733454524579121236006250000 : Int) = (13910349119534709262777516697671450678409 : Int) * 11350939311398733454524579121236006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P05LogArgument / pow2z q11EdgeS005G013082P05LogK) = N3.frac (13910349119534709262777516697671450678409) (11350939311398733454524579121236006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11350939311398733454524579121236006250000 : Nat) := by decide +kernel
  have hInt17 : ((1347429510789 : Int)-1) * 11350939311398733454524579121236006250000 < (13910349119534709262777516697671450678409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13910349119534709262777516697671450678409 : Int) * 1099511627776 ≤ (1347429510789 : Int) * 11350939311398733454524579121236006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082P05LogArgument / pow2z q11EdgeS005G013082P05LogK)) = N3.frac (1347429510789) 1099511627776 := root129_rup_cert (1347429510789 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P05LogUp = N3.frac (1347429510789) (1099511627776) := by simp only [q11EdgeS005G013082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1347429510789 : Int) * 1099511627776 = (1347429510789 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082P05LogArgument / pow2z q11EdgeS005G013082P05LogK)) = q11EdgeS005G013082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P05LogY_exact : logCoordinate q11EdgeS005G013082P05LogDown = q11EdgeS005G013082P05LogY := by
  have hBridge1 : q11EdgeS005G013082P05LogDown = N3.frac (336857377697) (274877906944) := by simp only [q11EdgeS005G013082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((336857377697 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (61979470753 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082P05LogDown - (1 : Rat)) = N3.frac (61979470753) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((336857377697 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (611735284641 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P05LogDown + (1 : Rat)) = N3.frac (611735284641) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61979470753 : Int) * 274877906944 * (611735284641 : Int) = (61979470753 : Int) * 274877906944 * (611735284641 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082P05LogDown - (1 : Rat)) / (q11EdgeS005G013082P05LogDown + (1 : Rat))) = N3.frac (61979470753) (611735284641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082P05LogDown = ((q11EdgeS005G013082P05LogDown - (1 : Rat)) / (q11EdgeS005G013082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082P05LogDown = N3.frac (61979470753) (611735284641) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61979470753 : Int) * 611735284641 = (61979470753 : Int) * 611735284641 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082P05LogDown = q11EdgeS005G013082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082P05LogH0 : Rat := ((105008625346981495768144528580430380637442557832008126224448393485756465222890381956914294262729362899488132063267263716 : Rat) / 104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755)
def q11EdgeS005G013082P05LogH1 : Rat := ((93792969305335338945194935211815074109811663055102072633838826106750274681630664145868713845329 : Rat) / 279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355)
def q11EdgeS005G013082P05LogH2 : Rat := ((150558875041582753648413543278414423248929837644642191033165700138019616 : Rat) / 747271040783985175773811956846546125237234569196377326769042090202879955)
def q11EdgeS005G013082P05LogH3 : Rat := ((57512944641427705737555312402610946802597701525 : Rat) / 399375193210973155597607104425409398250347904311)
def q11EdgeS005G013082P05LogH4 : Rat := ((51246836251558716505812 : Rat) / 457380071469206466165299)
def q11EdgeS005G013082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P05LogP1 : Rat := ((3841454794821982387009 : Rat) / 374220058474805290498881)
def q11EdgeS005G013082P05LogP2 : Rat := ((14756774940660798798994227786845013451966081 : Rat) / 140040652164886690923836257395922776009862252161)
def q11EdgeS005G013082P05LogP3 : Rat := ((56687483851910300164544776438693742804693129989218108224483041729 : Rat) / 52406021041993765573747851519108429562091774982603085253932821910331841)
def q11EdgeS005G013082P05LogP4 : Rat := ((217762406649314521915196890671884526201831174756461047626832231853456964281444374498561 : Rat) / 19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921)
def q11EdgeS005G013082P05LogP5 : Rat := ((836524441154983609843379241422865876659133426498651267413503476260814153527724737450344998988016098215594049 : Rat) / 7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401)
def q11EdgeS005G013082P05LogP6 : Rat := ((3213470825460591041956217960659283920610847787958818417894561531125384489268513588357470111066571987918203766885493487903955309441 : Rat) / 2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281)
theorem q11EdgeS005G013082P05LogH6_exact : hsum (q11EdgeS005G013082P05LogY ^ 2) 6 0 = q11EdgeS005G013082P05LogH6 := by
  have hBridge1 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge8 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082P05LogH5_exact : hsum (q11EdgeS005G013082P05LogY ^ 2) 5 1 = q11EdgeS005G013082P05LogH5 := by
  have hBridge1 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge8 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3841454794821982387009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 374220058474805290498881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH6)) = q11EdgeS005G013082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 5 0 q11EdgeS005G013082P05LogH6 q11EdgeS005G013082P05LogH5 q11EdgeS005G013082P05LogH6_exact hBridge32
theorem q11EdgeS005G013082P05LogH4_exact : hsum (q11EdgeS005G013082P05LogY ^ 2) 4 2 = q11EdgeS005G013082P05LogH4 := by
  have hBridge1 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge8 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P05LogH4 = N3.frac (51246836251558716505812) (457380071469206466165299) := by simp only [q11EdgeS005G013082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4116420643222858195487691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3841454794821982387009 : Int) * (1 : Int) * (4116420643222858195487691 : Int) = (3841454794821982387009 : Int) * 374220058474805290498881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH5) = N3.frac (3841454794821982387009) (4116420643222858195487691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4116420643222858195487691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (457380071469206466165299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4116420643222858195487691 + (3841454794821982387009 : Int) * 9) * (457380071469206466165299 : Int) = (51246836251558716505812 : Int) * 9 * 4116420643222858195487691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH5)) = N3.frac (51246836251558716505812) (457380071469206466165299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457380071469206466165299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (457380071469206466165299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51246836251558716505812 : Int) * 457380071469206466165299 = (51246836251558716505812 : Int) * 457380071469206466165299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH5)) = q11EdgeS005G013082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 4 1 q11EdgeS005G013082P05LogH5 q11EdgeS005G013082P05LogH4 q11EdgeS005G013082P05LogH5_exact hBridge32
theorem q11EdgeS005G013082P05LogH3_exact : hsum (q11EdgeS005G013082P05LogY ^ 2) 3 3 = q11EdgeS005G013082P05LogH3 := by
  have hBridge1 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge8 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P05LogH3 = N3.frac (57512944641427705737555312402610946802597701525) (399375193210973155597607104425409398250347904311) := by simp only [q11EdgeS005G013082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P05LogH4 = N3.frac (51246836251558716505812) (457380071469206466165299) := by simp only [q11EdgeS005G013082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (457380071469206466165299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57053599030139022228229586346487056892906843473 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3841454794821982387009 : Int) * (51246836251558716505812 : Int) * (57053599030139022228229586346487056892906843473 : Int) = (65620801612669072760818008017698558527265436 : Int) * 374220058474805290498881 * 457380071469206466165299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH4) = N3.frac (65620801612669072760818008017698558527265436) (57053599030139022228229586346487056892906843473) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57053599030139022228229586346487056892906843473 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (399375193210973155597607104425409398250347904311 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 57053599030139022228229586346487056892906843473 + (65620801612669072760818008017698558527265436 : Int) * 7) * (399375193210973155597607104425409398250347904311 : Int) = (57512944641427705737555312402610946802597701525 : Int) * 7 * 57053599030139022228229586346487056892906843473 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH4)) = N3.frac (57512944641427705737555312402610946802597701525) (399375193210973155597607104425409398250347904311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (399375193210973155597607104425409398250347904311 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (399375193210973155597607104425409398250347904311 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57512944641427705737555312402610946802597701525 : Int) * 399375193210973155597607104425409398250347904311 = (57512944641427705737555312402610946802597701525 : Int) * 399375193210973155597607104425409398250347904311 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH4)) = q11EdgeS005G013082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 3 2 q11EdgeS005G013082P05LogH4 q11EdgeS005G013082P05LogH3 q11EdgeS005G013082P05LogH4_exact hBridge32
theorem q11EdgeS005G013082P05LogH2_exact : hsum (q11EdgeS005G013082P05LogY ^ 2) 2 4 = q11EdgeS005G013082P05LogH2 := by
  have hBridge1 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge8 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P05LogH2 = N3.frac (150558875041582753648413543278414423248929837644642191033165700138019616) (747271040783985175773811956846546125237234569196377326769042090202879955) := by simp only [q11EdgeS005G013082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P05LogH3 = N3.frac (57512944641427705737555312402610946802597701525) (399375193210973155597607104425409398250347904311) := by simp only [q11EdgeS005G013082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (399375193210973155597607104425409398250347904311 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (149454208156797035154762391369309225047446913839275465353808418040575991 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3841454794821982387009 : Int) * (57512944641427705737555312402610946802597701525 : Int) * (149454208156797035154762391369309225047446913839275465353808418040575991 : Int) = (220933376957143698730230381821039640296584761073345135871456419488725 : Int) * 374220058474805290498881 * 399375193210973155597607104425409398250347904311 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH3) = N3.frac (220933376957143698730230381821039640296584761073345135871456419488725) (149454208156797035154762391369309225047446913839275465353808418040575991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (149454208156797035154762391369309225047446913839275465353808418040575991 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (747271040783985175773811956846546125237234569196377326769042090202879955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 149454208156797035154762391369309225047446913839275465353808418040575991 + (220933376957143698730230381821039640296584761073345135871456419488725 : Int) * 5) * (747271040783985175773811956846546125237234569196377326769042090202879955 : Int) = (150558875041582753648413543278414423248929837644642191033165700138019616 : Int) * 5 * 149454208156797035154762391369309225047446913839275465353808418040575991 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH3)) = N3.frac (150558875041582753648413543278414423248929837644642191033165700138019616) (747271040783985175773811956846546125237234569196377326769042090202879955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (747271040783985175773811956846546125237234569196377326769042090202879955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (747271040783985175773811956846546125237234569196377326769042090202879955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (150558875041582753648413543278414423248929837644642191033165700138019616 : Int) * 747271040783985175773811956846546125237234569196377326769042090202879955 = (150558875041582753648413543278414423248929837644642191033165700138019616 : Int) * 747271040783985175773811956846546125237234569196377326769042090202879955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH3)) = q11EdgeS005G013082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 2 3 q11EdgeS005G013082P05LogH3 q11EdgeS005G013082P05LogH2 q11EdgeS005G013082P05LogH3_exact hBridge32
theorem q11EdgeS005G013082P05LogH1_exact : hsum (q11EdgeS005G013082P05LogY ^ 2) 1 5 = q11EdgeS005G013082P05LogH1 := by
  have hBridge1 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge8 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P05LogH1 = N3.frac (93792969305335338945194935211815074109811663055102072633838826106750274681630664145868713845329) (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355) := by simp only [q11EdgeS005G013082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P05LogH2 = N3.frac (150558875041582753648413543278414423248929837644642191033165700138019616) (747271040783985175773811956846546125237234569196377326769042090202879955) := by simp only [q11EdgeS005G013082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (747271040783985175773811956846546125237234569196377326769042090202879955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3841454794821982387009 : Int) * (150558875041582753648413543278414423248929837644642191033165700138019616 : Int) * (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 : Int) = (578365112431491761842489142298721730758301195276541786110924006276715233634513188713745568544 : Int) * 374220058474805290498881 * 747271040783985175773811956846546125237234569196377326769042090202879955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH2) = N3.frac (578365112431491761842489142298721730758301195276541786110924006276715233634513188713745568544) (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 + (578365112431491761842489142298721730758301195276541786110924006276715233634513188713745568544 : Int) * 3) * (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 : Int) = (93792969305335338945194935211815074109811663055102072633838826106750274681630664145868713845329 : Int) * 3 * 279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH2)) = N3.frac (93792969305335338945194935211815074109811663055102072633838826106750274681630664145868713845329) (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (93792969305335338945194935211815074109811663055102072633838826106750274681630664145868713845329 : Int) * 279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 = (93792969305335338945194935211815074109811663055102072633838826106750274681630664145868713845329 : Int) * 279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH2)) = q11EdgeS005G013082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 1 4 q11EdgeS005G013082P05LogH2 q11EdgeS005G013082P05LogH1 q11EdgeS005G013082P05LogH2_exact hBridge32
theorem q11EdgeS005G013082P05LogH0_exact : hsum (q11EdgeS005G013082P05LogY ^ 2) 0 6 = q11EdgeS005G013082P05LogH0 := by
  have hBridge1 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge8 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P05LogH0 = N3.frac (105008625346981495768144528580430380637442557832008126224448393485756465222890381956914294262729362899488132063267263716) (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755) := by simp only [q11EdgeS005G013082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P05LogH1 = N3.frac (93792969305335338945194935211815074109811663055102072633838826106750274681630664145868713845329) (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355) := by simp only [q11EdgeS005G013082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3841454794821982387009 : Int) * (93792969305335338945194935211815074109811663055102072633838826106750274681630664145868713845329 : Int) * (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 : Int) = (360301451658571456362895397599319834956826155116405769664057184330814332346775995551224476934904419129742298644930961 : Int) * 374220058474805290498881 * 279643812578711541550057338208549057137160085579476592543183706301420678343988452871464904830355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH1) = N3.frac (360301451658571456362895397599319834956826155116405769664057184330814332346775995551224476934904419129742298644930961) (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 + (360301451658571456362895397599319834956826155116405769664057184330814332346775995551224476934904419129742298644930961 : Int) * 1) * (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 : Int) = (105008625346981495768144528580430380637442557832008126224448393485756465222890381956914294262729362899488132063267263716 : Int) * 1 * 104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH1)) = N3.frac (105008625346981495768144528580430380637442557832008126224448393485756465222890381956914294262729362899488132063267263716) (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (105008625346981495768144528580430380637442557832008126224448393485756465222890381956914294262729362899488132063267263716 : Int) * 104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 = (105008625346981495768144528580430380637442557832008126224448393485756465222890381956914294262729362899488132063267263716 : Int) * 104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P05LogY ^ 2) * q11EdgeS005G013082P05LogH1)) = q11EdgeS005G013082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 0 5 q11EdgeS005G013082P05LogH1 q11EdgeS005G013082P05LogH0 q11EdgeS005G013082P05LogH1_exact hBridge32
theorem q11EdgeS005G013082P05LogP0_exact : (q11EdgeS005G013082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P05LogP0 := by
  have hBridge1 : q11EdgeS005G013082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082P05LogP1_exact : (q11EdgeS005G013082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P05LogP1 := by
  have hBridge1 : q11EdgeS005G013082P05LogP1 = N3.frac (3841454794821982387009) (374220058474805290498881) := by simp only [q11EdgeS005G013082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge10 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3841454794821982387009 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 1 * 374220058474805290498881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P05LogP0 * (q11EdgeS005G013082P05LogY ^ 2)) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3841454794821982387009 : Int) * 374220058474805290498881 = (3841454794821982387009 : Int) * 374220058474805290498881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P05LogP0 * (q11EdgeS005G013082P05LogY ^ 2)) = q11EdgeS005G013082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 0 q11EdgeS005G013082P05LogP0 q11EdgeS005G013082P05LogP1 q11EdgeS005G013082P05LogP0_exact hBridge19
theorem q11EdgeS005G013082P05LogP2_exact : (q11EdgeS005G013082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P05LogP2 := by
  have hBridge1 : q11EdgeS005G013082P05LogP2 = N3.frac (14756774940660798798994227786845013451966081) (140040652164886690923836257395922776009862252161) := by simp only [q11EdgeS005G013082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P05LogP1 = N3.frac (3841454794821982387009) (374220058474805290498881) := by simp only [q11EdgeS005G013082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge10 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge9.trans hBridge8
  have hInt11 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (140040652164886690923836257395922776009862252161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3841454794821982387009 : Int) * (3841454794821982387009 : Int) * (140040652164886690923836257395922776009862252161 : Int) = (14756774940660798798994227786845013451966081 : Int) * 374220058474805290498881 * 374220058474805290498881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P05LogP1 * (q11EdgeS005G013082P05LogY ^ 2)) = N3.frac (14756774940660798798994227786845013451966081) (140040652164886690923836257395922776009862252161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (140040652164886690923836257395922776009862252161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (140040652164886690923836257395922776009862252161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14756774940660798798994227786845013451966081 : Int) * 140040652164886690923836257395922776009862252161 = (14756774940660798798994227786845013451966081 : Int) * 140040652164886690923836257395922776009862252161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P05LogP1 * (q11EdgeS005G013082P05LogY ^ 2)) = q11EdgeS005G013082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 1 q11EdgeS005G013082P05LogP1 q11EdgeS005G013082P05LogP2 q11EdgeS005G013082P05LogP1_exact hBridge19
theorem q11EdgeS005G013082P05LogP3_exact : (q11EdgeS005G013082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P05LogP3 := by
  have hBridge1 : q11EdgeS005G013082P05LogP3 = N3.frac (56687483851910300164544776438693742804693129989218108224483041729) (52406021041993765573747851519108429562091774982603085253932821910331841) := by simp only [q11EdgeS005G013082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P05LogP2 = N3.frac (14756774940660798798994227786845013451966081) (140040652164886690923836257395922776009862252161) := by simp only [q11EdgeS005G013082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge10 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge9.trans hBridge8
  have hInt11 : (140040652164886690923836257395922776009862252161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52406021041993765573747851519108429562091774982603085253932821910331841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14756774940660798798994227786845013451966081 : Int) * (3841454794821982387009 : Int) * (52406021041993765573747851519108429562091774982603085253932821910331841 : Int) = (56687483851910300164544776438693742804693129989218108224483041729 : Int) * 140040652164886690923836257395922776009862252161 * 374220058474805290498881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P05LogP2 * (q11EdgeS005G013082P05LogY ^ 2)) = N3.frac (56687483851910300164544776438693742804693129989218108224483041729) (52406021041993765573747851519108429562091774982603085253932821910331841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52406021041993765573747851519108429562091774982603085253932821910331841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (52406021041993765573747851519108429562091774982603085253932821910331841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (56687483851910300164544776438693742804693129989218108224483041729 : Int) * 52406021041993765573747851519108429562091774982603085253932821910331841 = (56687483851910300164544776438693742804693129989218108224483041729 : Int) * 52406021041993765573747851519108429562091774982603085253932821910331841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P05LogP2 * (q11EdgeS005G013082P05LogY ^ 2)) = q11EdgeS005G013082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 2 q11EdgeS005G013082P05LogP2 q11EdgeS005G013082P05LogP3 q11EdgeS005G013082P05LogP2_exact hBridge19
theorem q11EdgeS005G013082P05LogP4_exact : (q11EdgeS005G013082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P05LogP4 := by
  have hBridge1 : q11EdgeS005G013082P05LogP4 = N3.frac (217762406649314521915196890671884526201831174756461047626832231853456964281444374498561) (19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921) := by simp only [q11EdgeS005G013082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P05LogP3 = N3.frac (56687483851910300164544776438693742804693129989218108224483041729) (52406021041993765573747851519108429562091774982603085253932821910331841) := by simp only [q11EdgeS005G013082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge10 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge9.trans hBridge8
  have hInt11 : (52406021041993765573747851519108429562091774982603085253932821910331841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (56687483851910300164544776438693742804693129989218108224483041729 : Int) * (3841454794821982387009 : Int) * (19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921 : Int) = (217762406649314521915196890671884526201831174756461047626832231853456964281444374498561 : Int) * 52406021041993765573747851519108429562091774982603085253932821910331841 * 374220058474805290498881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P05LogP3 * (q11EdgeS005G013082P05LogY ^ 2)) = N3.frac (217762406649314521915196890671884526201831174756461047626832231853456964281444374498561) (19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (217762406649314521915196890671884526201831174756461047626832231853456964281444374498561 : Int) * 19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921 = (217762406649314521915196890671884526201831174756461047626832231853456964281444374498561 : Int) * 19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P05LogP3 * (q11EdgeS005G013082P05LogY ^ 2)) = q11EdgeS005G013082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 3 q11EdgeS005G013082P05LogP3 q11EdgeS005G013082P05LogP4 q11EdgeS005G013082P05LogP3_exact hBridge19
theorem q11EdgeS005G013082P05LogP5_exact : (q11EdgeS005G013082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P05LogP5 := by
  have hBridge1 : q11EdgeS005G013082P05LogP5 = N3.frac (836524441154983609843379241422865876659133426498651267413503476260814153527724737450344998988016098215594049) (7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401) := by simp only [q11EdgeS005G013082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P05LogP4 = N3.frac (217762406649314521915196890671884526201831174756461047626832231853456964281444374498561) (19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921) := by simp only [q11EdgeS005G013082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge10 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge9.trans hBridge8
  have hInt11 : (19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (217762406649314521915196890671884526201831174756461047626832231853456964281444374498561 : Int) * (3841454794821982387009 : Int) * (7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401 : Int) = (836524441154983609843379241422865876659133426498651267413503476260814153527724737450344998988016098215594049 : Int) * 19611384258766783433380644497742401409619018988690566230301194987372359260487501889687149169921 * 374220058474805290498881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P05LogP4 * (q11EdgeS005G013082P05LogY ^ 2)) = N3.frac (836524441154983609843379241422865876659133426498651267413503476260814153527724737450344998988016098215594049) (7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (836524441154983609843379241422865876659133426498651267413503476260814153527724737450344998988016098215594049 : Int) * 7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401 = (836524441154983609843379241422865876659133426498651267413503476260814153527724737450344998988016098215594049 : Int) * 7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P05LogP4 * (q11EdgeS005G013082P05LogY ^ 2)) = q11EdgeS005G013082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 4 q11EdgeS005G013082P05LogP4 q11EdgeS005G013082P05LogP5 q11EdgeS005G013082P05LogP4_exact hBridge19
theorem q11EdgeS005G013082P05LogP6_exact : (q11EdgeS005G013082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P05LogP6 := by
  have hBridge1 : q11EdgeS005G013082P05LogP6 = N3.frac (3213470825460591041956217960659283920610847787958818417894561531125384489268513588357470111066571987918203766885493487903955309441) (2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281) := by simp only [q11EdgeS005G013082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P05LogP5 = N3.frac (836524441154983609843379241422865876659133426498651267413503476260814153527724737450344998988016098215594049) (7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401) := by simp only [q11EdgeS005G013082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge10 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge9.trans hBridge8
  have hInt11 : (7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (836524441154983609843379241422865876659133426498651267413503476260814153527724737450344998988016098215594049 : Int) * (3841454794821982387009 : Int) * (2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281 : Int) = (3213470825460591041956217960659283920610847787958818417894561531125384489268513588357470111066571987918203766885493487903955309441 : Int) * 7338973364087581704982088560873866601732765598119679096829031376983097594921239898589098400562208776544614347129358401 * 374220058474805290498881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P05LogP5 * (q11EdgeS005G013082P05LogY ^ 2)) = N3.frac (3213470825460591041956217960659283920610847787958818417894561531125384489268513588357470111066571987918203766885493487903955309441) (2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3213470825460591041956217960659283920610847787958818417894561531125384489268513588357470111066571987918203766885493487903955309441 : Int) * 2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281 = (3213470825460591041956217960659283920610847787958818417894561531125384489268513588357470111066571987918203766885493487903955309441 : Int) * 2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P05LogP5 * (q11EdgeS005G013082P05LogY ^ 2)) = q11EdgeS005G013082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05LogY ^ 2) 5 q11EdgeS005G013082P05LogP5 q11EdgeS005G013082P05LogP6 q11EdgeS005G013082P05LogP5_exact hBridge19
def q11EdgeS005G013082P05LogPositive : QI := ⟨((223566563349 : Rat) / 1099511627776), ((223566563351 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082P05LogPositive_exact : logPos q11EdgeS005G013082P05LogArgument q11EdgeS005G013082P05LogK = q11EdgeS005G013082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082P05LogArgument q11EdgeS005G013082P05LogK q11EdgeS005G013082P05LogDown q11EdgeS005G013082P05LogUp q11EdgeS005G013082P05LogY q11EdgeS005G013082P05LogH0 q11EdgeS005G013082P05LogP6 q11EdgeS005G013082P05LogPositive
    q11EdgeS005G013082P05LogDown_exact q11EdgeS005G013082P05LogUp_exact q11EdgeS005G013082P05LogY_exact q11EdgeS005G013082P05LogH0_exact q11EdgeS005G013082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P05LogDown = N3.frac (336857377697) (274877906944) := by simp only [q11EdgeS005G013082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P05LogUp = N3.frac (1347429510789) (1099511627776) := by simp only [q11EdgeS005G013082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P05LogY = N3.frac (61979470753) (611735284641) := by simp only [q11EdgeS005G013082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082P05LogH0 = N3.frac (105008625346981495768144528580430380637442557832008126224448393485756465222890381956914294262729362899488132063267263716) (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755) := by simp only [q11EdgeS005G013082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P05LogP6 = N3.frac (3213470825460591041956217960659283920610847787958818417894561531125384489268513588357470111066571987918203766885493487903955309441) (2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281) := by simp only [q11EdgeS005G013082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (336857377697 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (611735284641 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 611735284641 ≤ (61979470753 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G013082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61979470753 : Int) * (105008625346981495768144528580430380637442557832008126224448393485756465222890381956914294262729362899488132063267263716 : Int) * (64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955 : Int) = (6508379023505974093793907078227757384871028509866458746586531517608278558362796054623568407384470245783147959885874917108160098148 : Int) * 611735284641 * 104648323895322924311781633182831060802485731676891720454784336301425650890543605961363069785794458480358389764622332755 := by decide +kernel
  have hBridge21 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogH0) = N3.frac (6508379023505974093793907078227757384871028509866458746586531517608278558362796054623568407384470245783147959885874917108160098148) (64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (6508379023505974093793907078227757384871028509866458746586531517608278558362796054623568407384470245783147959885874917108160098148 : Int) * (64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955 : Int) = (13016758047011948187587814156455514769742057019732917493173063035216557116725592109247136814768940491566295919771749834216320196296 : Int) * 1 * 64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogH0)) = N3.frac (13016758047011948187587814156455514769742057019732917493173063035216557116725592109247136814768940491566295919771749834216320196296) (64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1680064305479289862311284355948763940316057230476126059551755061327424554899942098300477286028011217599495312649126439978625853714631188490608567476793121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61979470753 : Int) * (3213470825460591041956217960659283920610847787958818417894561531125384489268513588357470111066571987918203766885493487903955309441 : Int) * (1680064305479289862311284355948763940316057230476126059551755061327424554899942098300477286028011217599495312649126439978625853714631188490608567476793121 : Int) = (199169221042253470239019206999175392355423214368328331700333708256144667128497680313384900057922260161145379725973873533515157374517524279073 : Int) * 611735284641 * 2746391041453893322817290257893446742899266651223106719013029260610824597863809881317513070087167539732138320929066724003276691210982738449281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) = N3.frac (199169221042253470239019206999175392355423214368328331700333708256144667128497680313384900057922260161145379725973873533515157374517524279073) (1680064305479289862311284355948763940316057230476126059551755061327424554899942098300477286028011217599495312649126439978625853714631188490608567476793121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (611735284641 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (61979470753 : Int) * (61979470753 : Int) * (374220058474805290498881 : Int) = (3841454794821982387009 : Int) * 611735284641 * 611735284641 := by decide +kernel
  have hBridge36 : (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) = N3.frac (3841454794821982387009) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G013082P05LogY ^ 2) = (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogY) := pow_two q11EdgeS005G013082P05LogY
  have hBridge38 : (q11EdgeS005G013082P05LogY ^ 2) = N3.frac (3841454794821982387009) (374220058474805290498881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 374220058474805290498881 - (3841454794821982387009 : Int) * 1) * (374220058474805290498881 : Int) = (370378603679983308111872 : Int) * 1 * 374220058474805290498881 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2)) = N3.frac (370378603679983308111872) (374220058474805290498881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1680064305479289862311284355948763940316057230476126059551755061327424554899942098300477286028011217599495312649126439978625853714631188490608567476793121 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (374220058474805290498881 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1662818059759066941849249045370838462827653441061773338027302211825330889455717267511937185973344215596829293739051799449930351647377674220640724689354752 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (370378603679983308111872 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (199169221042253470239019206999175392355423214368328331700333708256144667128497680313384900057922260161145379725973873533515157374517524279073 : Int) * 374220058474805290498881 * (1662818059759066941849249045370838462827653441061773338027302211825330889455717267511937185973344215596829293739051799449930351647377674220640724689354752 : Int) = (199169221042253470239019206999175392355423214368328331700333708256144667128497680313384900057922260161145379725973873533515157374517524279073 : Int) * 1680064305479289862311284355948763940316057230476126059551755061327424554899942098300477286028011217599495312649126439978625853714631188490608567476793121 * (370378603679983308111872 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) / ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2))) = N3.frac (199169221042253470239019206999175392355423214368328331700333708256144667128497680313384900057922260161145379725973873533515157374517524279073) (1662818059759066941849249045370838462827653441061773338027302211825330889455717267511937185973344215596829293739051799449930351647377674220640724689354752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1662818059759066941849249045370838462827653441061773338027302211825330889455717267511937185973344215596829293739051799449930351647377674220640724689354752 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (831409029879533470924624522685419231413826720530886669013651105912665444727858633755968592986672107798414646869525899724965175823688837110320362344677376 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (199169221042253470239019206999175392355423214368328331700333708256144667128497680313384900057922260161145379725973873533515157374517524279073 : Int) * (831409029879533470924624522685419231413826720530886669013651105912665444727858633755968592986672107798414646869525899724965175823688837110320362344677376 : Int) = (199169221042253470239019206999175392355423214368328331700333708256144667128497680313384900057922260161145379725973873533515157374517524279073 : Int) * 1 * 1662818059759066941849249045370838462827653441061773338027302211825330889455717267511937185973344215596829293739051799449930351647377674220640724689354752 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) / ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2)))) = N3.frac (199169221042253470239019206999175392355423214368328331700333708256144667128497680313384900057922260161145379725973873533515157374517524279073) (831409029879533470924624522685419231413826720530886669013651105912665444727858633755968592986672107798414646869525899724965175823688837110320362344677376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G013082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G013082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G013082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G013082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1347429510789 : Int) * 274877906944 - (336857377697 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G013082P05LogUp - q11EdgeS005G013082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1347429510788 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (336857377697 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1347429510788 : Int) = (1 : Int) * 1099511627776 * (336857377697 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G013082P05LogUp - q11EdgeS005G013082P05LogDown) / q11EdgeS005G013082P05LogDown) = N3.frac (1) (1347429510788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (831409029879533470924624522685419231413826720530886669013651105912665444727858633755968592986672107798414646869525899724965175823688837110320362344677376 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((13016758047011948187587814156455514769742057019732917493173063035216557116725592109247136814768940491566295919771749834216320196296 : Int) * 831409029879533470924624522685419231413826720530886669013651105912665444727858633755968592986672107798414646869525899724965175823688837110320362344677376 - (199169221042253470239019206999175392355423214368328331700333708256144667128497680313384900057922260161145379725973873533515157374517524279073 : Int) * 64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955) * (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) = (65085237043471690388202045604499282554363473939017174583513276640731467418882557108510748782636238536031534314113442897377873902904570693591967355420909407 : Int) * 64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955 * 831409029879533470924624522685419231413826720530886669013651105912665444727858633755968592986672107798414646869525899724965175823688837110320362344677376 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) / ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2))))) = N3.frac (65085237043471690388202045604499282554363473939017174583513276640731467418882557108510748782636238536031534314113442897377873902904570693591967355420909407) (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G013082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((65085237043471690388202045604499282554363473939017174583513276640731467418882557108510748782636238536031534314113442897377873902904570693591967355420909407 : Int) * 1 + (0 : Int) * 320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760) * (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) = (65085237043471690388202045604499282554363473939017174583513276640731467418882557108510748782636238536031534314113442897377873902904570693591967355420909407 : Int) * 320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) / ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2))))) + ((q11EdgeS005G013082P05LogK : Rat) * L2.lo)) = N3.frac (65085237043471690388202045604499282554363473939017174583513276640731467418882557108510748782636238536031534314113442897377873902904570693591967355420909407) (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (831409029879533470924624522685419231413826720530886669013651105912665444727858633755968592986672107798414646869525899724965175823688837110320362344677376 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((13016758047011948187587814156455514769742057019732917493173063035216557116725592109247136814768940491566295919771749834216320196296 : Int) * 831409029879533470924624522685419231413826720530886669013651105912665444727858633755968592986672107798414646869525899724965175823688837110320362344677376 + (199169221042253470239019206999175392355423214368328331700333708256144667128497680313384900057922260161145379725973873533515157374517524279073 : Int) * 64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955) * (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) = (65085237043625050688404580776583327343752838991130850458576889456140724374239788502199691996477544909076134454437524839766873785525377364770345849115795617 : Int) * 64017072205308930992480236404935009774224586947704506854543697937620889721625387927996981943758519956802495870353663719745342715955 * 831409029879533470924624522685419231413826720530886669013651105912665444727858633755968592986672107798414646869525899724965175823688837110320362344677376 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) / ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2))))) = N3.frac (65085237043625050688404580776583327343752838991130850458576889456140724374239788502199691996477544909076134454437524839766873785525377364770345849115795617) (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1347429510788 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((65085237043625050688404580776583327343752838991130850458576889456140724374239788502199691996477544909076134454437524839766873785525377364770345849115795617 : Int) * 1347429510788 + (1 : Int) * 320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760) * (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) = (65085237043862608552427036978730989193567549421838525450797256867939955456301054997361986294016092956639300040756482005121987037493773359111470349756031137 : Int) * 320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 * 1347429510788 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) / ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2))))) + ((q11EdgeS005G013082P05LogUp - q11EdgeS005G013082P05LogDown) / q11EdgeS005G013082P05LogDown)) = N3.frac (65085237043862608552427036978730989193567549421838525450797256867939955456301054997361986294016092956639300040756482005121987037493773359111470349756031137) (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G013082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((65085237043862608552427036978730989193567549421838525450797256867939955456301054997361986294016092956639300040756482005121987037493773359111470349756031137 : Int) * 1 + (0 : Int) * 320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760) * (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Int) = (65085237043862608552427036978730989193567549421838525450797256867939955456301054997361986294016092956639300040756482005121987037493773359111470349756031137 : Int) * 320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) / ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2))))) + ((q11EdgeS005G013082P05LogUp - q11EdgeS005G013082P05LogDown) / q11EdgeS005G013082P05LogDown)) + ((q11EdgeS005G013082P05LogK : Rat) * L2.hi)) = N3.frac (65085237043862608552427036978730989193567549421838525450797256867939955456301054997361986294016092956639300040756482005121987037493773359111470349756031137) (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Nat) := by decide +kernel
  have hInt113 : (223566563349 : Int) * 320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 ≤ (65085237043471690388202045604499282554363473939017174583513276640731467418882557108510748782636238536031534314113442897377873902904570693591967355420909407 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (65085237043471690388202045604499282554363473939017174583513276640731467418882557108510748782636238536031534314113442897377873902904570693591967355420909407 : Int) * 1099511627776 < ((223566563349 : Int)+1) * 320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) / ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2))))) + ((q11EdgeS005G013082P05LogK : Rat) * L2.lo))) = N3.frac (223566563349) 1099511627776 := root129_rdn_cert (223566563349 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 : Nat) := by decide +kernel
  have hInt117 : ((223566563351 : Int)-1) * 320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 < (65085237043862608552427036978730989193567549421838525450797256867939955456301054997361986294016092956639300040756482005121987037493773359111470349756031137 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (65085237043862608552427036978730989193567549421838525450797256867939955456301054997361986294016092956639300040756482005121987037493773359111470349756031137 : Int) * 1099511627776 ≤ (223566563351 : Int) * 320092476503620386305980441233886404094323287404391367570255675776376196220225573996047908299868761502389639044767471394111592692120202287473339502700789760 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) / ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2))))) + ((q11EdgeS005G013082P05LogUp - q11EdgeS005G013082P05LogDown) / q11EdgeS005G013082P05LogDown)) + ((q11EdgeS005G013082P05LogK : Rat) * L2.hi))) = N3.frac (223566563351) 1099511627776 := root129_rup_cert (223566563351 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G013082P05LogPositive.lo = N3.frac (223566563349) (1099511627776) := by simp only [q11EdgeS005G013082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G013082P05LogPositive.hi = N3.frac (223566563351) (1099511627776) := by simp only [q11EdgeS005G013082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (223566563349 : Int) * 1099511627776 = (223566563349 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) / ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2))))) + ((q11EdgeS005G013082P05LogK : Rat) * L2.lo))) = q11EdgeS005G013082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (223566563351 : Int) * 1099511627776 = (223566563351 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P05LogY * q11EdgeS005G013082P05LogP6) / ((1 : Rat) - (q11EdgeS005G013082P05LogY ^ 2))))) + ((q11EdgeS005G013082P05LogUp - q11EdgeS005G013082P05LogDown) / q11EdgeS005G013082P05LogDown)) + ((q11EdgeS005G013082P05LogK : Rat) * L2.hi))) = q11EdgeS005G013082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G013082P05LogValue : QI := ⟨((223566563349 : Rat) / 1099511627776), ((223566563351 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082P05LogValue_exact : logI q11EdgeS005G013082P05LogArgument = q11EdgeS005G013082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082P05LogArgument q11EdgeS005G013082P05LogK q11EdgeS005G013082P05LogPositive q11EdgeS005G013082P05LogValue q11EdgeS005G013082P05LogK_exact q11EdgeS005G013082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P05LogArgument = N3.frac (13910349119534709262777516697671450678409) (11350939311398733454524579121236006250000) := by simp only [q11EdgeS005G013082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (11350939311398733454524579121236006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 11350939311398733454524579121236006250000 < (13910349119534709262777516697671450678409 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P05LogPositive.lo = N3.frac (223566563349) (1099511627776) := by simp only [q11EdgeS005G013082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082P05LogPositive.hi = N3.frac (223566563351) (1099511627776) := by simp only [q11EdgeS005G013082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082P05LogValue.lo = N3.frac (223566563349) (1099511627776) := by simp only [q11EdgeS005G013082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082P05LogValue.hi = N3.frac (223566563351) (1099511627776) := by simp only [q11EdgeS005G013082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (223566563349 : Int) * 1099511627776 = (223566563349 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P05LogPositive.lo = q11EdgeS005G013082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (223566563351 : Int) * 1099511627776 = (223566563351 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082P05LogPositive.hi = q11EdgeS005G013082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082P05AtanMagnitude : Rat := ((9358427413323057347 : Rat) / 117570272415625000000)
def q11EdgeS005G013082P05AtanReduced : Rat := ((9358427413323057347 : Rat) / 117570272415625000000)
def q11EdgeS005G013082P05AtanRatio : Rat := ((9358427413323057347 : Rat) / 117570272415625000000)
def q11EdgeS005G013082P05AtanDown : Rat := ((21879892653 : Rat) / 274877906944)
def q11EdgeS005G013082P05AtanUp : Rat := ((87519570613 : Rat) / 1099511627776)
def q11EdgeS005G013082P05AtanIndex : Nat := 0
theorem q11EdgeS005G013082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082P05AtanArgument = q11EdgeS005G013082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082P05AtanArgument = N3.frac (-9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (117570272415625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-9358427413323057347 : Int) * 1 < (0 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G013082P05AtanArgument) = N3.frac (9358427413323057347) (117570272415625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-9358427413323057347) (117570272415625000000))
  have hBridge8 : q11EdgeS005G013082P05AtanMagnitude = N3.frac (9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9358427413323057347 : Int) * 117570272415625000000 = (9358427413323057347 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G013082P05AtanArgument) = q11EdgeS005G013082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G013082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082P05AtanMagnitude = q11EdgeS005G013082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G013082P05AtanMagnitude = N3.frac (9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (117570272415625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (9358427413323057347 : Int) * 1 ≤ (1 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P05AtanReduced = N3.frac (9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9358427413323057347 : Int) * 117570272415625000000 = (9358427413323057347 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P05AtanMagnitude = q11EdgeS005G013082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P05AtanIndex_exact : atIdx q11EdgeS005G013082P05AtanReduced = q11EdgeS005G013082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G013082P05AtanReduced = N3.frac (9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (117570272415625000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (9358427413323057347 : Int) * 8 < (1 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G013082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G013082P05AtanIndex]
theorem q11EdgeS005G013082P05AtanRatio_exact : (q11EdgeS005G013082P05AtanReduced - (q11EdgeS005G013082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082P05AtanReduced * ((q11EdgeS005G013082P05AtanIndex : Rat) / 4)) = q11EdgeS005G013082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G013082P05AtanReduced = N3.frac (9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G013082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G013082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G013082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9358427413323057347 : Int) * 1 - (0 : Int) * 117570272415625000000) * (117570272415625000000 : Int) = (9358427413323057347 : Int) * 117570272415625000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082P05AtanReduced - ((q11EdgeS005G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (9358427413323057347) (117570272415625000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9358427413323057347 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 117570272415625000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P05AtanReduced * ((q11EdgeS005G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082P05AtanReduced * ((q11EdgeS005G013082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (9358427413323057347 : Int) * 1 * (117570272415625000000 : Int) = (9358427413323057347 : Int) * 117570272415625000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082P05AtanReduced - ((q11EdgeS005G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P05AtanReduced * ((q11EdgeS005G013082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9358427413323057347) (117570272415625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082P05AtanRatio = N3.frac (9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (9358427413323057347 : Int) * 117570272415625000000 = (9358427413323057347 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082P05AtanReduced - ((q11EdgeS005G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P05AtanReduced * ((q11EdgeS005G013082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082P05AtanDown_exact : rdn q11EdgeS005G013082P05AtanRatio = q11EdgeS005G013082P05AtanDown := by
  have hBridge1 : q11EdgeS005G013082P05AtanRatio = N3.frac (9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (117570272415625000000 : Nat) := by decide +kernel
  have hInt3 : (87519570612 : Int) * 117570272415625000000 ≤ (9358427413323057347 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9358427413323057347 : Int) * 1099511627776 < ((87519570612 : Int)+1) * 117570272415625000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082P05AtanRatio) = N3.frac (87519570612) 1099511627776 := root129_rdn_cert (87519570612 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (87519570612 : Int) * 274877906944 = (21879892653 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082P05AtanRatio) = q11EdgeS005G013082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082P05AtanUp_exact : rup q11EdgeS005G013082P05AtanRatio = q11EdgeS005G013082P05AtanUp := by
  have hBridge1 : q11EdgeS005G013082P05AtanRatio = N3.frac (9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (117570272415625000000 : Nat) := by decide +kernel
  have hInt3 : ((87519570613 : Int)-1) * 117570272415625000000 < (9358427413323057347 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9358427413323057347 : Int) * 1099511627776 ≤ (87519570613 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082P05AtanRatio) = N3.frac (87519570613) 1099511627776 := root129_rup_cert (87519570613 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P05AtanUp = N3.frac (87519570613) (1099511627776) := by simp only [q11EdgeS005G013082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (87519570613 : Int) * 1099511627776 = (87519570613 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082P05AtanRatio) = q11EdgeS005G013082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082P05AtanH0 : Rat := ((946115962657144331870539582285653612139691209567357180257100032588273160596208910526384356301887878479929211801340357 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G013082P05AtanH1 : Rat := ((12500653916932229300766276067475079395908710097939253079877516403677361431031820181143460888201 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G013082P05AtanH2 : Rat := ((33065072725828432062331753433589178358129018429880404130722826889203317 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G013082P05AtanH3 : Rat := ((62491032964068242235665295014304275804858309751 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G013082P05AtanH4 : Rat := ((826827933662496327204815 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G013082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P05AtanP1 : Rat := ((478729702506803378409 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G013082P05AtanP2 : Rat := ((229182128062252464893517272602776047371281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G013082P05AtanP3 : Rat := ((109716291987118236740152619519301963728673553968050634362071929 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G013082P05AtanP4 : Rat := ((52524447823142688758958533265039226978496092149525533484366503815408796150263580961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G013082P05AtanP5 : Rat := ((25145013280707215698890928859037488272787084243518494781745521186617513507999397735281579668869090871049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G013082P05AtanP6 : Rat := ((12037664727402585401581365680172021587824130337978716911309253613967155869147768699132113339944966580797350975202053769781041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G013082P05AtanH6_exact : hsum (-q11EdgeS005G013082P05AtanDown ^ 2) 6 0 = q11EdgeS005G013082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge8 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (-478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082P05AtanH5_exact : hsum (-q11EdgeS005G013082P05AtanDown ^ 2) 5 1 = q11EdgeS005G013082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge8 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (-478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-478729702506803378409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH6)) = q11EdgeS005G013082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P05AtanDown ^ 2) 5 0 q11EdgeS005G013082P05AtanH6 q11EdgeS005G013082P05AtanH5 q11EdgeS005G013082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0c8713f293398eff : q11EdgeS005G013082P05AtanH4 = N3.frac (826827933662496327204815) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanH4_exact : hsum (-q11EdgeS005G013082P05AtanDown ^ 2) 4 2 = q11EdgeS005G013082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge8 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (-478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P05AtanH4 = N3.frac (826827933662496327204815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c8713f293398eff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-478729702506803378409 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-478729702506803378409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH5) = N3.frac (-478729702506803378409) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-478729702506803378409 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826827933662496327204815 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH5)) = N3.frac (826827933662496327204815) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826827933662496327204815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826827933662496327204815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH5)) = q11EdgeS005G013082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P05AtanDown ^ 2) 4 1 q11EdgeS005G013082P05AtanH5 q11EdgeS005G013082P05AtanH4 q11EdgeS005G013082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7bf13f763df4a319 : q11EdgeS005G013082P05AtanH3 = N3.frac (62491032964068242235665295014304275804858309751) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanH3_exact : hsum (-q11EdgeS005G013082P05AtanDown ^ 2) 3 3 = q11EdgeS005G013082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge8 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (-478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P05AtanH3 = N3.frac (62491032964068242235665295014304275804858309751) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7bf13f763df4a319
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P05AtanH4 = N3.frac (826827933662496327204815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c8713f293398eff
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-478729702506803378409 : Int) * (826827933662496327204815 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-43980787856284647271326805924787170854648815 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH4) = N3.frac (-43980787856284647271326805924787170854648815) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-43980787856284647271326805924787170854648815 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62491032964068242235665295014304275804858309751 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH4)) = N3.frac (62491032964068242235665295014304275804858309751) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62491032964068242235665295014304275804858309751 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62491032964068242235665295014304275804858309751 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH4)) = q11EdgeS005G013082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P05AtanDown ^ 2) 3 2 q11EdgeS005G013082P05AtanH4 q11EdgeS005G013082P05AtanH3 q11EdgeS005G013082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_819ef70e93c8a44e : q11EdgeS005G013082P05AtanH2 = N3.frac (33065072725828432062331753433589178358129018429880404130722826889203317) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanH2_exact : hsum (-q11EdgeS005G013082P05AtanDown ^ 2) 2 4 = q11EdgeS005G013082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge8 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (-478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P05AtanH2 = N3.frac (33065072725828432062331753433589178358129018429880404130722826889203317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_819ef70e93c8a44e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P05AtanH3 = N3.frac (62491032964068242235665295014304275804858309751) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7bf13f763df4a319
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-478729702506803378409 : Int) * (62491032964068242235665295014304275804858309751 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-29916313620231232939601830723801326358388699737916233199364187566159 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH3) = N3.frac (-29916313620231232939601830723801326358388699737916233199364187566159) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-29916313620231232939601830723801326358388699737916233199364187566159 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33065072725828432062331753433589178358129018429880404130722826889203317 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH3)) = N3.frac (33065072725828432062331753433589178358129018429880404130722826889203317) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33065072725828432062331753433589178358129018429880404130722826889203317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33065072725828432062331753433589178358129018429880404130722826889203317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH3)) = q11EdgeS005G013082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P05AtanDown ^ 2) 2 3 q11EdgeS005G013082P05AtanH3 q11EdgeS005G013082P05AtanH2 q11EdgeS005G013082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d09beef33dfa65f5 : q11EdgeS005G013082P05AtanH1 = N3.frac (12500653916932229300766276067475079395908710097939253079877516403677361431031820181143460888201) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanH1_exact : hsum (-q11EdgeS005G013082P05AtanDown ^ 2) 1 5 = q11EdgeS005G013082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge8 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (-478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P05AtanH1 = N3.frac (12500653916932229300766276067475079395908710097939253079877516403677361431031820181143460888201) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d09beef33dfa65f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P05AtanH2 = N3.frac (33065072725828432062331753433589178358129018429880404130722826889203317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_819ef70e93c8a44e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-478729702506803378409 : Int) * (33065072725828432062331753433589178358129018429880404130722826889203317 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-15829232429401663549116457708896692056111735680971408013702921448542458503444642982088982653 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH2) = N3.frac (-15829232429401663549116457708896692056111735680971408013702921448542458503444642982088982653) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-15829232429401663549116457708896692056111735680971408013702921448542458503444642982088982653 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12500653916932229300766276067475079395908710097939253079877516403677361431031820181143460888201 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH2)) = N3.frac (12500653916932229300766276067475079395908710097939253079877516403677361431031820181143460888201) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12500653916932229300766276067475079395908710097939253079877516403677361431031820181143460888201 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12500653916932229300766276067475079395908710097939253079877516403677361431031820181143460888201 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH2)) = q11EdgeS005G013082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P05AtanDown ^ 2) 1 4 q11EdgeS005G013082P05AtanH2 q11EdgeS005G013082P05AtanH1 q11EdgeS005G013082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_865b63d72e6c40f5 : q11EdgeS005G013082P05AtanH0 = N3.frac (946115962657144331870539582285653612139691209567357180257100032588273160596208910526384356301887878479929211801340357) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanH0_exact : hsum (-q11EdgeS005G013082P05AtanDown ^ 2) 0 6 = q11EdgeS005G013082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge8 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (-478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P05AtanH0 = N3.frac (946115962657144331870539582285653612139691209567357180257100032588273160596208910526384356301887878479929211801340357) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_865b63d72e6c40f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P05AtanH1 = N3.frac (12500653916932229300766276067475079395908710097939253079877516403677361431031820181143460888201) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d09beef33dfa65f5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-478729702506803378409 : Int) * (12500653916932229300766276067475079395908710097939253079877516403677361431031820181143460888201 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1994811443597824174924820124052095045040016628217630190405777451389519530442719810771425456280404126980274215417403 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH1) = N3.frac (-1994811443597824174924820124052095045040016628217630190405777451389519530442719810771425456280404126980274215417403) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1994811443597824174924820124052095045040016628217630190405777451389519530442719810771425456280404126980274215417403 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946115962657144331870539582285653612139691209567357180257100032588273160596208910526384356301887878479929211801340357 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH1)) = N3.frac (946115962657144331870539582285653612139691209567357180257100032588273160596208910526384356301887878479929211801340357) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946115962657144331870539582285653612139691209567357180257100032588273160596208910526384356301887878479929211801340357 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946115962657144331870539582285653612139691209567357180257100032588273160596208910526384356301887878479929211801340357 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P05AtanDown ^ 2)) * q11EdgeS005G013082P05AtanH1)) = q11EdgeS005G013082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P05AtanDown ^ 2) 0 5 q11EdgeS005G013082P05AtanH1 q11EdgeS005G013082P05AtanH0 q11EdgeS005G013082P05AtanH1_exact hBridge33
theorem q11EdgeS005G013082P05AtanP0_exact : (q11EdgeS005G013082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G013082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f947ff0b631fda6d : q11EdgeS005G013082P05AtanP1 = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanP1_exact : (q11EdgeS005G013082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G013082P05AtanP1 = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f947ff0b631fda6d
  have hBridge2 : q11EdgeS005G013082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge10 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (478729702506803378409 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P05AtanP0 * (q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478729702506803378409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (478729702506803378409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P05AtanP0 * (q11EdgeS005G013082P05AtanDown ^ 2)) = q11EdgeS005G013082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05AtanDown ^ 2) 0 q11EdgeS005G013082P05AtanP0 q11EdgeS005G013082P05AtanP1 q11EdgeS005G013082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9751ef1617c448da : q11EdgeS005G013082P05AtanP2 = N3.frac (229182128062252464893517272602776047371281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanP2_exact : (q11EdgeS005G013082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G013082P05AtanP2 = N3.frac (229182128062252464893517272602776047371281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9751ef1617c448da
  have hBridge2 : q11EdgeS005G013082P05AtanP1 = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f947ff0b631fda6d
  have hBridge3 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge10 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (478729702506803378409 : Int) * (478729702506803378409 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (229182128062252464893517272602776047371281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P05AtanP1 * (q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (229182128062252464893517272602776047371281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229182128062252464893517272602776047371281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (229182128062252464893517272602776047371281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P05AtanP1 * (q11EdgeS005G013082P05AtanDown ^ 2)) = q11EdgeS005G013082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05AtanDown ^ 2) 1 q11EdgeS005G013082P05AtanP1 q11EdgeS005G013082P05AtanP2 q11EdgeS005G013082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99e9571f0f58e7cb : q11EdgeS005G013082P05AtanP3 = N3.frac (109716291987118236740152619519301963728673553968050634362071929) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanP3_exact : (q11EdgeS005G013082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G013082P05AtanP3 = N3.frac (109716291987118236740152619519301963728673553968050634362071929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_99e9571f0f58e7cb
  have hBridge2 : q11EdgeS005G013082P05AtanP2 = N3.frac (229182128062252464893517272602776047371281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9751ef1617c448da
  have hBridge3 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge10 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (229182128062252464893517272602776047371281 : Int) * (478729702506803378409 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (109716291987118236740152619519301963728673553968050634362071929 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P05AtanP2 * (q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (109716291987118236740152619519301963728673553968050634362071929) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109716291987118236740152619519301963728673553968050634362071929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (109716291987118236740152619519301963728673553968050634362071929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P05AtanP2 * (q11EdgeS005G013082P05AtanDown ^ 2)) = q11EdgeS005G013082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05AtanDown ^ 2) 2 q11EdgeS005G013082P05AtanP2 q11EdgeS005G013082P05AtanP3 q11EdgeS005G013082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3b61d3d41fe33ebc : q11EdgeS005G013082P05AtanP4 = N3.frac (52524447823142688758958533265039226978496092149525533484366503815408796150263580961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanP4_exact : (q11EdgeS005G013082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G013082P05AtanP4 = N3.frac (52524447823142688758958533265039226978496092149525533484366503815408796150263580961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3b61d3d41fe33ebc
  have hBridge2 : q11EdgeS005G013082P05AtanP3 = N3.frac (109716291987118236740152619519301963728673553968050634362071929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_99e9571f0f58e7cb
  have hBridge3 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge10 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109716291987118236740152619519301963728673553968050634362071929 : Int) * (478729702506803378409 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (52524447823142688758958533265039226978496092149525533484366503815408796150263580961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P05AtanP3 * (q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (52524447823142688758958533265039226978496092149525533484366503815408796150263580961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52524447823142688758958533265039226978496092149525533484366503815408796150263580961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (52524447823142688758958533265039226978496092149525533484366503815408796150263580961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P05AtanP3 * (q11EdgeS005G013082P05AtanDown ^ 2)) = q11EdgeS005G013082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05AtanDown ^ 2) 3 q11EdgeS005G013082P05AtanP3 q11EdgeS005G013082P05AtanP4 q11EdgeS005G013082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_201bd73d5f417430 : q11EdgeS005G013082P05AtanP5 = N3.frac (25145013280707215698890928859037488272787084243518494781745521186617513507999397735281579668869090871049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanP5_exact : (q11EdgeS005G013082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G013082P05AtanP5 = N3.frac (25145013280707215698890928859037488272787084243518494781745521186617513507999397735281579668869090871049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_201bd73d5f417430
  have hBridge2 : q11EdgeS005G013082P05AtanP4 = N3.frac (52524447823142688758958533265039226978496092149525533484366503815408796150263580961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3b61d3d41fe33ebc
  have hBridge3 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge10 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52524447823142688758958533265039226978496092149525533484366503815408796150263580961 : Int) * (478729702506803378409 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (25145013280707215698890928859037488272787084243518494781745521186617513507999397735281579668869090871049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P05AtanP4 * (q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (25145013280707215698890928859037488272787084243518494781745521186617513507999397735281579668869090871049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25145013280707215698890928859037488272787084243518494781745521186617513507999397735281579668869090871049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (25145013280707215698890928859037488272787084243518494781745521186617513507999397735281579668869090871049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P05AtanP4 * (q11EdgeS005G013082P05AtanDown ^ 2)) = q11EdgeS005G013082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05AtanDown ^ 2) 4 q11EdgeS005G013082P05AtanP4 q11EdgeS005G013082P05AtanP5 q11EdgeS005G013082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_89cc3f1d298aa9ad : q11EdgeS005G013082P05AtanP6 = N3.frac (12037664727402585401581365680172021587824130337978716911309253613967155869147768699132113339944966580797350975202053769781041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanP6_exact : (q11EdgeS005G013082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G013082P05AtanP6 = N3.frac (12037664727402585401581365680172021587824130337978716911309253613967155869147768699132113339944966580797350975202053769781041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_89cc3f1d298aa9ad
  have hBridge2 : q11EdgeS005G013082P05AtanP5 = N3.frac (25145013280707215698890928859037488272787084243518494781745521186617513507999397735281579668869090871049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_201bd73d5f417430
  have hBridge3 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21879892653 : Int) * (21879892653 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478729702506803378409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P05AtanDown ^ 2) = (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanDown) := pow_two q11EdgeS005G013082P05AtanDown
  have hBridge10 : (q11EdgeS005G013082P05AtanDown ^ 2) = N3.frac (478729702506803378409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25145013280707215698890928859037488272787084243518494781745521186617513507999397735281579668869090871049 : Int) * (478729702506803378409 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (12037664727402585401581365680172021587824130337978716911309253613967155869147768699132113339944966580797350975202053769781041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P05AtanP5 * (q11EdgeS005G013082P05AtanDown ^ 2)) = N3.frac (12037664727402585401581365680172021587824130337978716911309253613967155869147768699132113339944966580797350975202053769781041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12037664727402585401581365680172021587824130337978716911309253613967155869147768699132113339944966580797350975202053769781041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (12037664727402585401581365680172021587824130337978716911309253613967155869147768699132113339944966580797350975202053769781041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P05AtanP5 * (q11EdgeS005G013082P05AtanDown ^ 2)) = q11EdgeS005G013082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P05AtanDown ^ 2) 5 q11EdgeS005G013082P05AtanP5 q11EdgeS005G013082P05AtanP6 q11EdgeS005G013082P05AtanP5_exact hBridge19
def q11EdgeS005G013082P05AtanSeries : QI := ⟨((20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Rat) / (5005 * 2 ^ 494)), ((20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G013082P05AtanShifted : QI := ⟨((20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Rat) / (5005 * 2 ^ 494)), ((20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G013082P05AtanPositive : QI := ⟨((20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Rat) / (5005 * 2 ^ 494)), ((20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G013082P05AtanValue : QI := ⟨((-87335430695 : Rat) / 1099511627776), ((-87335430693 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0a666d69f12eef19 : q11EdgeS005G013082P05AtanSeries.lo = N3.frac (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87c677db5e705aeb : q11EdgeS005G013082P05AtanSeries.hi = N3.frac (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanSeries_exact : atser q11EdgeS005G013082P05AtanRatio = q11EdgeS005G013082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082P05AtanRatio q11EdgeS005G013082P05AtanDown q11EdgeS005G013082P05AtanUp q11EdgeS005G013082P05AtanH0 q11EdgeS005G013082P05AtanP6 q11EdgeS005G013082P05AtanSeries
    q11EdgeS005G013082P05AtanDown_exact q11EdgeS005G013082P05AtanUp_exact q11EdgeS005G013082P05AtanH0_exact q11EdgeS005G013082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P05AtanDown = N3.frac (21879892653) (274877906944) := by simp only [q11EdgeS005G013082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P05AtanUp = N3.frac (87519570613) (1099511627776) := by simp only [q11EdgeS005G013082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P05AtanH0 = N3.frac (946115962657144331870539582285653612139691209567357180257100032588273160596208910526384356301887878479929211801340357) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_865b63d72e6c40f5
  have hBridge7 : q11EdgeS005G013082P05AtanP6 = N3.frac (12037664727402585401581365680172021587824130337978716911309253613967155869147768699132113339944966580797350975202053769781041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_89cc3f1d298aa9ad
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (21879892653 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G013082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (21879892653 : Int) * (946115962657144331870539582285653612139691209567357180257100032588273160596208910526384356301887878479929211801340357 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (20700915700228074624854812753597561415558141305901501676934119654114218500486080441079371440103810842382759969252227772676697121 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanH0) = N3.frac (20700915700228074624854812753597561415558141305901501676934119654114218500486080441079371440103810842382759969252227772676697121) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21879892653 : Int) * (12037664727402585401581365680172021587824130337978716911309253613967155869147768699132113339944966580797350975202053769781041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (263382812028373076101265177527302162915590583638054935018122190759153671884672093731484094143025165715518490484185801467943152394591773 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanP6) = N3.frac (263382812028373076101265177527302162915590583638054935018122190759153671884672093731484094143025165715518490484185801467943152394591773) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (263382812028373076101265177527302162915590583638054935018122190759153671884672093731484094143025165715518490484185801467943152394591773 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (263382812028373076101265177527302162915590583638054935018122190759153671884672093731484094143025165715518490484185801467943152394591773 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanP6) / (13 : Rat)) = N3.frac (263382812028373076101265177527302162915590583638054935018122190759153671884672093731484094143025165715518490484185801467943152394591773) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((20700915700228074624854812753597561415558141305901501676934119654114218500486080441079371440103810842382759969252227772676697121 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (263382812028373076101265177527302162915590583638054935018122190759153671884672093731484094143025165715518490484185801467943152394591773 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanH0) - ((q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanP6) / (13 : Rat))) = N3.frac (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((20700915700228074624854812753597561415558141305901501676934119654114218500486080441079371440103810842382759969252227772676697121 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (263382812028373076101265177527302162915590583638054935018122190759153671884672093731484094143025165715518490484185801467943152394591773 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (20333520577233252299683088921419814491189036732899835410857081713724449463946838782442576367405572971152542520571166000418188618346481623653666615429533 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanH0) + ((q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanP6) / (13 : Rat))) = N3.frac (20333520577233252299683088921419814491189036732899835410857081713724449463946838782442576367405572971152542520571166000418188618346481623653666615429533) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((87519570613 : Int) * 274877906944 - (21879892653 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G013082P05AtanUp - q11EdgeS005G013082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((20333520577233252299683088921419814491189036732899835410857081713724449463946838782442576367405572971152542520571166000418188618346481623653666615429533 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanH0) + ((q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P05AtanUp - q11EdgeS005G013082P05AtanDown)) = N3.frac (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G013082P05AtanSeries.lo = N3.frac (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a666d69f12eef19
  have hBridge52 : q11EdgeS005G013082P05AtanSeries.hi = N3.frac (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87c677db5e705aeb
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanH0) - ((q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanP6) / (13 : Rat))) = q11EdgeS005G013082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanH0) + ((q11EdgeS005G013082P05AtanDown * q11EdgeS005G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P05AtanUp - q11EdgeS005G013082P05AtanDown)) = q11EdgeS005G013082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a4e57c8dc086254b : q11EdgeS005G013082P05AtanShifted.lo = N3.frac (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_415cb4d47cc93230 : q11EdgeS005G013082P05AtanShifted.hi = N3.frac (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanShifted_exact : atanS q11EdgeS005G013082P05AtanReduced = q11EdgeS005G013082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082P05AtanReduced q11EdgeS005G013082P05AtanRatio q11EdgeS005G013082P05AtanIndex q11EdgeS005G013082P05AtanSeries q11EdgeS005G013082P05AtanShifted
    q11EdgeS005G013082P05AtanIndex_exact q11EdgeS005G013082P05AtanRatio_exact q11EdgeS005G013082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P05AtanSeries.lo = N3.frac (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a666d69f12eef19
  have hBridge5 : q11EdgeS005G013082P05AtanSeries.hi = N3.frac (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87c677db5e705aeb
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G013082P05AtanSeries.lo) = N3.frac (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G013082P05AtanSeries.hi) = N3.frac (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G013082P05AtanShifted.lo = N3.frac (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4e57c8dc086254b
  have hBridge17 : q11EdgeS005G013082P05AtanShifted.hi = N3.frac (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_415cb4d47cc93230
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G013082P05AtanSeries.lo) = q11EdgeS005G013082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G013082P05AtanSeries.hi) = q11EdgeS005G013082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G013082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fd06aa08184efa61 : q11EdgeS005G013082P05AtanPositive.lo = N3.frac (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_652ea1b64000b6ea : q11EdgeS005G013082P05AtanPositive.hi = N3.frac (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P05AtanPositive_exact : atanP q11EdgeS005G013082P05AtanMagnitude = q11EdgeS005G013082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082P05AtanMagnitude q11EdgeS005G013082P05AtanReduced q11EdgeS005G013082P05AtanShifted q11EdgeS005G013082P05AtanPositive
    q11EdgeS005G013082P05AtanReduced_exact q11EdgeS005G013082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P05AtanMagnitude = N3.frac (9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (117570272415625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (9358427413323057347 : Int) * 1 ≤ (1 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P05AtanShifted.lo = N3.frac (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4e57c8dc086254b
  have hBridge10 : q11EdgeS005G013082P05AtanShifted.hi = N3.frac (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_415cb4d47cc93230
  have hBridge11 : q11EdgeS005G013082P05AtanPositive.lo = N3.frac (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd06aa08184efa61
  have hBridge12 : q11EdgeS005G013082P05AtanPositive.hi = N3.frac (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_652ea1b64000b6ea
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt15 : (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G013082P05AtanShifted.lo = q11EdgeS005G013082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G013082P05AtanShifted.hi = q11EdgeS005G013082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G013082P05AtanValue_exact : atanI q11EdgeS005G013082P05AtanArgument = q11EdgeS005G013082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082P05AtanArgument q11EdgeS005G013082P05AtanMagnitude q11EdgeS005G013082P05AtanPositive q11EdgeS005G013082P05AtanValue
    q11EdgeS005G013082P05AtanMagnitude_exact q11EdgeS005G013082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P05AtanArgument = N3.frac (-9358427413323057347) (117570272415625000000) := by simp only [q11EdgeS005G013082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (117570272415625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-9358427413323057347 : Int) * 1 < (0 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P05AtanPositive.lo = N3.frac (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd06aa08184efa61
  have hBridge10 : q11EdgeS005G013082P05AtanPositive.hi = N3.frac (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_652ea1b64000b6ea
  have hBridge11 : (-q11EdgeS005G013082P05AtanPositive.hi) = N3.frac (-20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453) (((5005 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((5005 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (-87335430695 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) ≤ (-20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 215282783319624509100792856533923979543692089578150829358107574206736643427645643309552851382516645747326307925527400883545101121257360039051007593807872 rfl
  have hInt14 : (-20333520577466073279849457720600573893331722345343993811512443434793816404548381159211059990205418488517175265891589451339107800462151427247344462039453 : Int) * 1099511627776 < ((-87335430695 : Int)+1) * ((5005 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40706591563503460577582368975796860406999995428810721756952946063906319869313671490302880056407577792364127294135695294597592144557583589572574915330047 rfl
  have hBridge15 : (rdn (-q11EdgeS005G013082P05AtanPositive.hi)) = N3.frac (-87335430695) 1099511627776 := root129_rdn_cert (-87335430695 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G013082P05AtanPositive.lo) = N3.frac (-20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323) (((5005 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((5005 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt18 : ((-87335430693 : Int)-1) * ((5005 * 2 ^ 494 : Nat) : Int) < (-20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 215505769517198292369957714621274153147880517017573106211395193990932400891634096588585335096619462576665165375603792876202796037501808072145498466680831 rfl
  have hInt19 : (-20333520577233049494917827074151216517002340710234390406107680411424485509859954234115225169893399728400052391193565051180515795279351307426322779764323 : Int) * 1099511627776 ≤ (-87335430693 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40483605365929677308417510888446686802811567989388444903665326279710562405325218211270396342304760963025269844059303301939897228313135556478084042457088 rfl
  have hBridge20 : (rup (-q11EdgeS005G013082P05AtanPositive.lo)) = N3.frac (-87335430693) 1099511627776 := root129_rup_cert (-87335430693 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G013082P05AtanValue.lo = N3.frac (-87335430695) (1099511627776) := by simp only [q11EdgeS005G013082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G013082P05AtanValue.hi = N3.frac (-87335430693) (1099511627776) := by simp only [q11EdgeS005G013082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-87335430695 : Int) * 1099511627776 = (-87335430695 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G013082P05AtanPositive.hi)) = q11EdgeS005G013082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-87335430693 : Int) * 1099511627776 = (-87335430693 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G013082P05AtanPositive.lo)) = q11EdgeS005G013082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G013082P05 : EV := ⟨⟨((-1201964965 : Rat) / 137438953472), ((-9615719717 : Rat) / 1099511627776)⟩, ⟨((223566563349 : Rat) / 2199023255552), ((223566563351 : Rat) / 2199023255552)⟩, ⟨((-87335430695 : Rat) / 1099511627776), ((-87335430693 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G013082P05AtU_exact : edge q11EdgeS005G013082P05U q11EdgeS005G013082Y = q11EdgeS005G013082P05 := by
  refine q11Edge082_exact q11EdgeS005G013082P05U q11EdgeS005G013082Y q11EdgeS005G013082P05LogArgument q11EdgeS005G013082P05AtanArgument q11EdgeS005G013082P05LogValue q11EdgeS005G013082P05AtanValue q11EdgeS005G013082P05
    q11EdgeS005G013082P05LogArgument_exact q11EdgeS005G013082P05AtanArgument_exact q11EdgeS005G013082P05LogValue_exact q11EdgeS005G013082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P05U = N3.frac (-9358427413323057347) (106540787078933922500) := by simp only [q11EdgeS005G013082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (106540787078933922500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-9358427413323057347 : Int) * 1 < (0 : Int) * 106540787078933922500 := by decide +kernel
  have hBridge19 : q11EdgeS005G013082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082P05LogValue.lo = N3.frac (223566563349) (1099511627776) := by simp only [q11EdgeS005G013082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082P05LogValue.hi = N3.frac (223566563351) (1099511627776) := by simp only [q11EdgeS005G013082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (223566563349 : Int) * (2199023255552 : Int) = (223566563349 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.lo) = N3.frac (223566563349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (223566563351 : Int) * (2199023255552 : Int) = (223566563351 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.hi) = N3.frac (223566563351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082P05AtanValue.lo = N3.frac (-87335430695) (1099511627776) := by simp only [q11EdgeS005G013082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082P05AtanValue.hi = N3.frac (-87335430693) (1099511627776) := by simp only [q11EdgeS005G013082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((223566563351 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1975456692201 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1975456692201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-9358427413323057347 : Int) * (-1975456692201 : Int) * (234285668451389730653439262720000 : Int) = (18487168062126327504108850650747 : Int) * 106540787078933922500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.hi) - (1 : Rat))) = N3.frac (18487168062126327504108850650747) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (-87335430695 : Int) * (2928570855642371633167990784 : Int) = (-256701259458677185565234375 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082P05AtanValue.lo) = N3.frac (-256701259458677185565234375) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((18487168062126327504108850650747 : Int) * 2928570855642371633167990784 + (-256701259458677185565234375 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (-2048932694567847341109899349253 : Int) * 234285668451389730653439262720000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P05AtanValue.lo)) = N3.frac (-2048932694567847341109899349253) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((223566563349 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1975456692203 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1975456692203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-9358427413323057347 : Int) * (-1975456692203 : Int) * (234285668451389730653439262720000 : Int) = (18487168062145044358935496765441 : Int) * 106540787078933922500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.lo) - (1 : Rat))) = N3.frac (18487168062145044358935496765441) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (-87335430693 : Int) * (2928570855642371633167990784 : Int) = (-256701259452798671944453125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082P05AtanValue.hi) = N3.frac (-256701259452798671944453125) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((18487168062145044358935496765441 : Int) * 2928570855642371633167990784 + (-256701259452798671944453125 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (-2048932694078849396620753234559 : Int) * 234285668451389730653439262720000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P05AtanValue.hi)) = N3.frac (-2048932694078849396620753234559) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt79 : (-9615719720 : Int) * 234285668451389730653439262720000 ≤ (-2048932694567847341109899349253 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2048932694567847341109899349253 : Int) * 1099511627776 < ((-9615719720 : Int)+1) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P05AtanValue.lo))) = N3.frac (-9615719720) 1099511627776 := root129_rdn_cert (-9615719720 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt83 : ((-9615719717 : Int)-1) * 234285668451389730653439262720000 < (-2048932694078849396620753234559 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2048932694078849396620753234559 : Int) * 1099511627776 ≤ (-9615719717 : Int) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P05AtanValue.hi))) = N3.frac (-9615719717) 1099511627776 := root129_rup_cert (-9615719717 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082P05.g.lo = N3.frac (-1201964965) (137438953472) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-9615719720 : Int) * 137438953472 = (-1201964965 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P05AtanValue.lo))) = q11EdgeS005G013082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082P05.g.hi = N3.frac (-9615719717) (1099511627776) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-9615719717 : Int) * 1099511627776 = (-9615719717 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P05AtanValue.hi))) = q11EdgeS005G013082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082P05.l.lo = N3.frac (223566563349) (2199023255552) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (223566563349 : Int) * 2199023255552 = (223566563349 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.lo) = q11EdgeS005G013082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082P05.l.hi = N3.frac (223566563351) (2199023255552) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (223566563351 : Int) * 2199023255552 = (223566563351 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P05LogValue.hi) = q11EdgeS005G013082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082P05.a.lo = N3.frac (-87335430695) (1099511627776) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-87335430695 : Int) * 1099511627776 = (-87335430695 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082P05AtanValue.lo = q11EdgeS005G013082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082P05.a.hi = N3.frac (-87335430693) (1099511627776) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-87335430693 : Int) * 1099511627776 = (-87335430693 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082P05AtanValue.hi = q11EdgeS005G013082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082P05_exact : edge (q11EdgeS005G013082X - pinnedEdge 5) q11EdgeS005G013082Y = q11EdgeS005G013082P05 := by
  rw [q11EdgeS005G013082P05U_exact]
  exact q11EdgeS005G013082P05AtU_exact

end Li2Lean.P0.Q11Data
end
