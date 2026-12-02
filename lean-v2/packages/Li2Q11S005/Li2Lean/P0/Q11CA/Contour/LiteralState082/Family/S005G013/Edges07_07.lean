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

def q11EdgeS005G013082P07U : Rat := ((-8998406045764134493 : Rat) / 26635196769733480625)
def q11EdgeS005G013082P07LogArgument : Rat := ((944894371107211575204101110955892367049 : Rat) / 709433706962420840907786195077250390625)
def q11EdgeS005G013082P07AtanArgument : Rat := ((-8998406045764134493 : Rat) / 29392568103906250000)
theorem q11EdgeS005G013082P07U_exact : q11EdgeS005G013082X - pinnedEdge 7 = q11EdgeS005G013082P07U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26635196769733480625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 32 - (36 : Int) * 213081574157867845000) * (26635196769733480625 : Int) = (-8998406045764134493 : Int) * 213081574157867845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X - pinnedEdge 7) = N3.frac (-8998406045764134493) (26635196769733480625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082P07U = N3.frac (-8998406045764134493) (26635196769733480625) := by simp only [q11EdgeS005G013082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (26635196769733480625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26635196769733480625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-8998406045764134493 : Int) * 26635196769733480625 = (-8998406045764134493 : Int) * 26635196769733480625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X - pinnedEdge 7) = q11EdgeS005G013082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082P07LogArgument_exact : q11EdgeS005G013082P07U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082P07LogArgument := by
  have hBridge1 : q11EdgeS005G013082P07U = N3.frac (-8998406045764134493) (26635196769733480625) := by simp only [q11EdgeS005G013082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (26635196769733480625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (26635196769733480625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (709433706962420840907786195077250390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-8998406045764134493 : Int) * (-8998406045764134493 : Int) * (709433706962420840907786195077250390625 : Int) = (80971311364444526907592321893392367049 : Int) * 26635196769733480625 * 26635196769733480625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P07U * q11EdgeS005G013082P07U) = N3.frac (80971311364444526907592321893392367049) (709433706962420840907786195077250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07U ^ 2) = (q11EdgeS005G013082P07U * q11EdgeS005G013082P07U) := pow_two q11EdgeS005G013082P07U
  have hBridge8 : (q11EdgeS005G013082P07U ^ 2) = N3.frac (80971311364444526907592321893392367049) (709433706962420840907786195077250390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47028108966250000 : Int) * (47028108966250000 : Int) * (1816150289823797352723932659397761 : Int) = (2211643032941483643639062500000000 : Int) * 42616314831573569 * 42616314831573569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G013082Y * q11EdgeS005G013082Y) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G013082Y ^ 2) = (q11EdgeS005G013082Y * q11EdgeS005G013082Y) := pow_two q11EdgeS005G013082Y
  have hBridge16 : (q11EdgeS005G013082Y ^ 2) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := hBridge15.trans hBridge14
  have hInt17 : (709433706962420840907786195077250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (709433706962420840907786195077250390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((80971311364444526907592321893392367049 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 709433706962420840907786195077250390625) * (709433706962420840907786195077250390625 : Int) = (944894371107211575204101110955892367049 : Int) * 709433706962420840907786195077250390625 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082P07U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (944894371107211575204101110955892367049) (709433706962420840907786195077250390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082P07LogArgument = N3.frac (944894371107211575204101110955892367049) (709433706962420840907786195077250390625) := by simp only [q11EdgeS005G013082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (709433706962420840907786195077250390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (709433706962420840907786195077250390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (944894371107211575204101110955892367049 : Int) * 709433706962420840907786195077250390625 = (944894371107211575204101110955892367049 : Int) * 709433706962420840907786195077250390625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082P07U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082P07AtanArgument_exact : q11EdgeS005G013082P07U / q11EdgeS005G013082Y = q11EdgeS005G013082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G013082P07U = N3.frac (-8998406045764134493) (26635196769733480625) := by simp only [q11EdgeS005G013082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (26635196769733480625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (29392568103906250000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-8998406045764134493 : Int) * 42616314831573569 * (29392568103906250000 : Int) = (-8998406045764134493 : Int) * 26635196769733480625 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P07U / q11EdgeS005G013082Y) = N3.frac (-8998406045764134493) (29392568103906250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082P07AtanArgument = N3.frac (-8998406045764134493) (29392568103906250000) := by simp only [q11EdgeS005G013082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (29392568103906250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (29392568103906250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-8998406045764134493 : Int) * 29392568103906250000 = (-8998406045764134493 : Int) * 29392568103906250000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P07U / q11EdgeS005G013082Y) = q11EdgeS005G013082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082P07LogK : Int := 0
def q11EdgeS005G013082P07LogDown : Rat := ((366109735785 : Rat) / 274877906944)
def q11EdgeS005G013082P07LogUp : Rat := ((1464438943141 : Rat) / 1099511627776)
def q11EdgeS005G013082P07LogY : Rat := ((91231828841 : Rat) / 640987642729)
theorem q11EdgeS005G013082P07LogK_exact : logRed q11EdgeS005G013082P07LogArgument = q11EdgeS005G013082P07LogK := by
  have hBridge1 : q11EdgeS005G013082P07LogArgument = N3.frac (944894371107211575204101110955892367049) (709433706962420840907786195077250390625) := by simp only [q11EdgeS005G013082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (709433706962420840907786195077250390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-101166365592597564222891689460034366426 : Int) * 944894371107211575204101110955892367049 + (134743427688421446573740404019276191755 : Int) * 709433706962420840907786195077250390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082P07LogArgument.num = (944894371107211575204101110955892367049 : Int) ∧ q11EdgeS005G013082P07LogArgument.den = (709433706962420840907786195077250390625 : Nat) := N3.canonical hInt2 (-101166365592597564222891689460034366426) (134743427688421446573740404019276191755) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 944894371107211575204101110955892367049 := by decide +kernel
  have hInt6 : (944894371107211575204101110955892367049 : Nat) < 2 ^ (129 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 944894371107211575204101110955892367049 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 129 ≤ 709433706962420840907786195077250390625 := by decide +kernel
  have hInt9 : (709433706962420840907786195077250390625 : Nat) < 2 ^ (129 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 709433706962420840907786195077250390625 = 129 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (709433706962420840907786195077250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (709433706962420840907786195077250390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (944894371107211575204101110955892367049 : Int) * 1 * (709433706962420840907786195077250390625 : Int) = (944894371107211575204101110955892367049 : Int) * 709433706962420840907786195077250390625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P07LogArgument / pow2z (0 : Int)) = N3.frac (944894371107211575204101110955892367049) (709433706962420840907786195077250390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (709433706962420840907786195077250390625 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (944894371107211575204101110955892367049 : Int) * 3 ≤ (4 : Int) * 709433706962420840907786195077250390625 := by decide +kernel
  have hBridge42 : (q11EdgeS005G013082P07LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (709433706962420840907786195077250390625 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 709433706962420840907786195077250390625 ≤ (944894371107211575204101110955892367049 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G013082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 129 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 944894371107211575204101110955892367049 : Int) - (Nat.log2 709433706962420840907786195077250390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G013082P07LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G013082P07LogDown_exact : rdn (q11EdgeS005G013082P07LogArgument / pow2z q11EdgeS005G013082P07LogK) = q11EdgeS005G013082P07LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P07LogArgument = N3.frac (944894371107211575204101110955892367049) (709433706962420840907786195077250390625) := by simp only [q11EdgeS005G013082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (709433706962420840907786195077250390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (709433706962420840907786195077250390625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (944894371107211575204101110955892367049 : Int) * 1 * (709433706962420840907786195077250390625 : Int) = (944894371107211575204101110955892367049 : Int) * 709433706962420840907786195077250390625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P07LogArgument / pow2z q11EdgeS005G013082P07LogK) = N3.frac (944894371107211575204101110955892367049) (709433706962420840907786195077250390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (709433706962420840907786195077250390625 : Nat) := by decide +kernel
  have hInt17 : (1464438943140 : Int) * 709433706962420840907786195077250390625 ≤ (944894371107211575204101110955892367049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (944894371107211575204101110955892367049 : Int) * 1099511627776 < ((1464438943140 : Int)+1) * 709433706962420840907786195077250390625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082P07LogArgument / pow2z q11EdgeS005G013082P07LogK)) = N3.frac (1464438943140) 1099511627776 := root129_rdn_cert (1464438943140 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P07LogDown = N3.frac (366109735785) (274877906944) := by simp only [q11EdgeS005G013082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1464438943140 : Int) * 274877906944 = (366109735785 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082P07LogArgument / pow2z q11EdgeS005G013082P07LogK)) = q11EdgeS005G013082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P07LogUp_exact : rup (q11EdgeS005G013082P07LogArgument / pow2z q11EdgeS005G013082P07LogK) = q11EdgeS005G013082P07LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P07LogArgument = N3.frac (944894371107211575204101110955892367049) (709433706962420840907786195077250390625) := by simp only [q11EdgeS005G013082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (709433706962420840907786195077250390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (709433706962420840907786195077250390625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (944894371107211575204101110955892367049 : Int) * 1 * (709433706962420840907786195077250390625 : Int) = (944894371107211575204101110955892367049 : Int) * 709433706962420840907786195077250390625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P07LogArgument / pow2z q11EdgeS005G013082P07LogK) = N3.frac (944894371107211575204101110955892367049) (709433706962420840907786195077250390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (709433706962420840907786195077250390625 : Nat) := by decide +kernel
  have hInt17 : ((1464438943141 : Int)-1) * 709433706962420840907786195077250390625 < (944894371107211575204101110955892367049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (944894371107211575204101110955892367049 : Int) * 1099511627776 ≤ (1464438943141 : Int) * 709433706962420840907786195077250390625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082P07LogArgument / pow2z q11EdgeS005G013082P07LogK)) = N3.frac (1464438943141) 1099511627776 := root129_rup_cert (1464438943141 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P07LogUp = N3.frac (1464438943141) (1099511627776) := by simp only [q11EdgeS005G013082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1464438943141 : Int) * 1099511627776 = (1464438943141 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082P07LogArgument / pow2z q11EdgeS005G013082P07LogK)) = q11EdgeS005G013082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P07LogY_exact : logCoordinate q11EdgeS005G013082P07LogDown = q11EdgeS005G013082P07LogY := by
  have hBridge1 : q11EdgeS005G013082P07LogDown = N3.frac (366109735785) (274877906944) := by simp only [q11EdgeS005G013082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((366109735785 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (91231828841 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082P07LogDown - (1 : Rat)) = N3.frac (91231828841) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((366109735785 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (640987642729 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P07LogDown + (1 : Rat)) = N3.frac (640987642729) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (91231828841 : Int) * 274877906944 * (640987642729 : Int) = (91231828841 : Int) * 274877906944 * (640987642729 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082P07LogDown - (1 : Rat)) / (q11EdgeS005G013082P07LogDown + (1 : Rat))) = N3.frac (91231828841) (640987642729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082P07LogDown = ((q11EdgeS005G013082P07LogDown - (1 : Rat)) / (q11EdgeS005G013082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082P07LogDown = N3.frac (91231828841) (640987642729) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (91231828841 : Int) * 640987642729 = (91231828841 : Int) * 640987642729 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082P07LogDown = q11EdgeS005G013082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082P07LogH0 : Rat := ((5835263370659332933077168900194621834970506061865491302955322723765099166987401192940006824327233774777196185982087758964 : Rat) / 5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495)
def q11EdgeS005G013082P07LogH1 : Rat := ((4759976072186750116484250268998847100862651492676565049498112241596730706827240554265287736207749 : Rat) / 14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695)
def q11EdgeS005G013082P07LogH2 : Rat := ((6967412279399196590698588280403259944674222238848784599784101914231567264 : Rat) / 34332319170489051820103166236926692615216447121305470966319442668858824895)
def q11EdgeS005G013082P07LogH3 : Rat := ((2425698774276780597193662435014755783502049506297 : Rat) / 16712207638457942193721784427288354306501367559619)
def q11EdgeS005G013082P07LogH4 : Rat := ((4594425958787143286871380 : Rat) / 40675650654996734510176659)
def q11EdgeS005G013082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P07LogP1 : Rat := ((8323246593673519403281 : Rat) / 410865158131280146567441)
def q11EdgeS005G013082P07LogP2 : Rat := ((69276433859097843806809580929861994313564961 : Rat) / 168810178166241840340624085124124790974761288481)
def q11EdgeS005G013082P07LogP3 : Rat := ((576604842139584992912889238467987746522839262851180760736550037041 : Rat) / 69358220546442528929501345933185237606497872972334284780443318522947121)
def q11EdgeS005G013082P07LogP4 : Rat := ((4799224288233958171902922987600715324718575108871604315781043443053075866307452766931521 : Rat) / 28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361)
def q11EdgeS005G013082P07LogP5 : Rat := ((39945127209318513020018529540549805381695300506123391552352448519386495893630675095158222948024763393309720401 : Rat) / 11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201)
def q11EdgeS005G013082P07LogP6 : Rat := ((332473143978815729587699208467160132213722650515042795612768702239087883795446471560553319086769682205230248639679019385098472035681 : Rat) / 4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641)
theorem q11EdgeS005G013082P07LogH6_exact : hsum (q11EdgeS005G013082P07LogY ^ 2) 6 0 = q11EdgeS005G013082P07LogH6 := by
  have hBridge1 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge8 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082P07LogH5_exact : hsum (q11EdgeS005G013082P07LogY ^ 2) 5 1 = q11EdgeS005G013082P07LogH5 := by
  have hBridge1 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge8 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8323246593673519403281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 410865158131280146567441 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH6)) = q11EdgeS005G013082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 5 0 q11EdgeS005G013082P07LogH6 q11EdgeS005G013082P07LogH5 q11EdgeS005G013082P07LogH6_exact hBridge32
theorem q11EdgeS005G013082P07LogH4_exact : hsum (q11EdgeS005G013082P07LogY ^ 2) 4 2 = q11EdgeS005G013082P07LogH4 := by
  have hBridge1 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge8 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P07LogH4 = N3.frac (4594425958787143286871380) (40675650654996734510176659) := by simp only [q11EdgeS005G013082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4519516739444081612241851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8323246593673519403281 : Int) * (1 : Int) * (4519516739444081612241851 : Int) = (8323246593673519403281 : Int) * 410865158131280146567441 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH5) = N3.frac (8323246593673519403281) (4519516739444081612241851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4519516739444081612241851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40675650654996734510176659 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4519516739444081612241851 + (8323246593673519403281 : Int) * 9) * (40675650654996734510176659 : Int) = (4594425958787143286871380 : Int) * 9 * 4519516739444081612241851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH5)) = N3.frac (4594425958787143286871380) (40675650654996734510176659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40675650654996734510176659 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40675650654996734510176659 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4594425958787143286871380 : Int) * 40675650654996734510176659 = (4594425958787143286871380 : Int) * 40675650654996734510176659 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH5)) = q11EdgeS005G013082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 4 1 q11EdgeS005G013082P07LogH5 q11EdgeS005G013082P07LogH4 q11EdgeS005G013082P07LogH5_exact hBridge32
theorem q11EdgeS005G013082P07LogH3_exact : hsum (q11EdgeS005G013082P07LogY ^ 2) 3 3 = q11EdgeS005G013082P07LogH3 := by
  have hBridge1 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge8 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P07LogH3 = N3.frac (2425698774276780597193662435014755783502049506297) (16712207638457942193721784427288354306501367559619) := by simp only [q11EdgeS005G013082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P07LogH4 = N3.frac (4594425958787143286871380) (40675650654996734510176659) := by simp only [q11EdgeS005G013082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40675650654996734510176659 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16712207638457942193721784427288354306501367559619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8323246593673519403281 : Int) * (4594425958787143286871380 : Int) * (16712207638457942193721784427288354306501367559619 : Int) = (38240540211360283804836088259276596858996997780 : Int) * 410865158131280146567441 * 40675650654996734510176659 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH4) = N3.frac (38240540211360283804836088259276596858996997780) (16712207638457942193721784427288354306501367559619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16712207638457942193721784427288354306501367559619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16712207638457942193721784427288354306501367559619 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16712207638457942193721784427288354306501367559619 + (38240540211360283804836088259276596858996997780 : Int) * 7) * (16712207638457942193721784427288354306501367559619 : Int) = (2425698774276780597193662435014755783502049506297 : Int) * 7 * 16712207638457942193721784427288354306501367559619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH4)) = N3.frac (2425698774276780597193662435014755783502049506297) (16712207638457942193721784427288354306501367559619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16712207638457942193721784427288354306501367559619 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16712207638457942193721784427288354306501367559619 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2425698774276780597193662435014755783502049506297 : Int) * 16712207638457942193721784427288354306501367559619 = (2425698774276780597193662435014755783502049506297 : Int) * 16712207638457942193721784427288354306501367559619 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH4)) = q11EdgeS005G013082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 3 2 q11EdgeS005G013082P07LogH4 q11EdgeS005G013082P07LogH3 q11EdgeS005G013082P07LogH4_exact hBridge32
theorem q11EdgeS005G013082P07LogH2_exact : hsum (q11EdgeS005G013082P07LogY ^ 2) 2 4 = q11EdgeS005G013082P07LogH2 := by
  have hBridge1 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge8 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P07LogH2 = N3.frac (6967412279399196590698588280403259944674222238848784599784101914231567264) (34332319170489051820103166236926692615216447121305470966319442668858824895) := by simp only [q11EdgeS005G013082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P07LogH3 = N3.frac (2425698774276780597193662435014755783502049506297) (16712207638457942193721784427288354306501367559619) := by simp only [q11EdgeS005G013082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16712207638457942193721784427288354306501367559619 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6866463834097810364020633247385338523043289424261094193263888533771764979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8323246593673519403281 : Int) * (2425698774276780597193662435014755783502049506297 : Int) * (6866463834097810364020633247385338523043289424261094193263888533771764979 : Int) = (20189689060277245335591006603584284326186562917538081304042676091960457 : Int) * 410865158131280146567441 * 16712207638457942193721784427288354306501367559619 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH3) = N3.frac (20189689060277245335591006603584284326186562917538081304042676091960457) (6866463834097810364020633247385338523043289424261094193263888533771764979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6866463834097810364020633247385338523043289424261094193263888533771764979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34332319170489051820103166236926692615216447121305470966319442668858824895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6866463834097810364020633247385338523043289424261094193263888533771764979 + (20189689060277245335591006603584284326186562917538081304042676091960457 : Int) * 5) * (34332319170489051820103166236926692615216447121305470966319442668858824895 : Int) = (6967412279399196590698588280403259944674222238848784599784101914231567264 : Int) * 5 * 6866463834097810364020633247385338523043289424261094193263888533771764979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH3)) = N3.frac (6967412279399196590698588280403259944674222238848784599784101914231567264) (34332319170489051820103166236926692615216447121305470966319442668858824895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34332319170489051820103166236926692615216447121305470966319442668858824895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34332319170489051820103166236926692615216447121305470966319442668858824895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6967412279399196590698588280403259944674222238848784599784101914231567264 : Int) * 34332319170489051820103166236926692615216447121305470966319442668858824895 = (6967412279399196590698588280403259944674222238848784599784101914231567264 : Int) * 34332319170489051820103166236926692615216447121305470966319442668858824895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH3)) = q11EdgeS005G013082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 2 3 q11EdgeS005G013082P07LogH3 q11EdgeS005G013082P07LogH2 q11EdgeS005G013082P07LogH3_exact hBridge32
theorem q11EdgeS005G013082P07LogH1_exact : hsum (q11EdgeS005G013082P07LogY ^ 2) 1 5 = q11EdgeS005G013082P07LogH1 := by
  have hBridge1 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge8 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P07LogH1 = N3.frac (4759976072186750116484250268998847100862651492676565049498112241596730706827240554265287736207749) (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695) := by simp only [q11EdgeS005G013082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P07LogH2 = N3.frac (6967412279399196590698588280403259944674222238848784599784101914231567264) (34332319170489051820103166236926692615216447121305470966319442668858824895) := by simp only [q11EdgeS005G013082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34332319170489051820103166236926692615216447121305470966319442668858824895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8323246593673519403281 : Int) * (6967412279399196590698588280403259944674222238848784599784101914231567264 : Int) * (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 : Int) = (57991490521228414471302899331734284774149392288407089898596108053231361165842066577302693793184 : Int) * 410865158131280146567441 * 34332319170489051820103166236926692615216447121305470966319442668858824895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH2) = N3.frac (57991490521228414471302899331734284774149392288407089898596108053231361165842066577302693793184) (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 + (57991490521228414471302899331734284774149392288407089898596108053231361165842066577302693793184 : Int) * 3) * (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 : Int) = (4759976072186750116484250268998847100862651492676565049498112241596730706827240554265287736207749 : Int) * 3 * 14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH2)) = N3.frac (4759976072186750116484250268998847100862651492676565049498112241596730706827240554265287736207749) (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4759976072186750116484250268998847100862651492676565049498112241596730706827240554265287736207749 : Int) * 14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 = (4759976072186750116484250268998847100862651492676565049498112241596730706827240554265287736207749 : Int) * 14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH2)) = q11EdgeS005G013082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 1 4 q11EdgeS005G013082P07LogH2 q11EdgeS005G013082P07LogH1 q11EdgeS005G013082P07LogH2_exact hBridge32
theorem q11EdgeS005G013082P07LogH0_exact : hsum (q11EdgeS005G013082P07LogY ^ 2) 0 6 = q11EdgeS005G013082P07LogH0 := by
  have hBridge1 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge8 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P07LogH0 = N3.frac (5835263370659332933077168900194621834970506061865491302955322723765099166987401192940006824327233774777196185982087758964) (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495) := by simp only [q11EdgeS005G013082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P07LogH1 = N3.frac (4759976072186750116484250268998847100862651492676565049498112241596730706827240554265287736207749) (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695) := by simp only [q11EdgeS005G013082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8323246593673519403281 : Int) * (4759976072186750116484250268998847100862651492676565049498112241596730706827240554265287736207749 : Int) * (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 : Int) = (39618454628795826210540947308853117135993758630016554352865023108472330521034503155182720179420429899911567444328224469 : Int) * 410865158131280146567441 * 14105953744996565106038842109001338448265506301164473878798548400630498036984195463063955127243695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH1) = N3.frac (39618454628795826210540947308853117135993758630016554352865023108472330521034503155182720179420429899911567444328224469) (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 + (39618454628795826210540947308853117135993758630016554352865023108472330521034503155182720179420429899911567444328224469 : Int) * 1) * (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 : Int) = (5835263370659332933077168900194621834970506061865491302955322723765099166987401192940006824327233774777196185982087758964 : Int) * 1 * 5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH1)) = N3.frac (5835263370659332933077168900194621834970506061865491302955322723765099166987401192940006824327233774777196185982087758964) (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5835263370659332933077168900194621834970506061865491302955322723765099166987401192940006824327233774777196185982087758964 : Int) * 5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 = (5835263370659332933077168900194621834970506061865491302955322723765099166987401192940006824327233774777196185982087758964 : Int) * 5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P07LogY ^ 2) * q11EdgeS005G013082P07LogH1)) = q11EdgeS005G013082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 0 5 q11EdgeS005G013082P07LogH1 q11EdgeS005G013082P07LogH0 q11EdgeS005G013082P07LogH1_exact hBridge32
theorem q11EdgeS005G013082P07LogP0_exact : (q11EdgeS005G013082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P07LogP0 := by
  have hBridge1 : q11EdgeS005G013082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082P07LogP1_exact : (q11EdgeS005G013082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P07LogP1 := by
  have hBridge1 : q11EdgeS005G013082P07LogP1 = N3.frac (8323246593673519403281) (410865158131280146567441) := by simp only [q11EdgeS005G013082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge10 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8323246593673519403281 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 1 * 410865158131280146567441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P07LogP0 * (q11EdgeS005G013082P07LogY ^ 2)) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8323246593673519403281 : Int) * 410865158131280146567441 = (8323246593673519403281 : Int) * 410865158131280146567441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P07LogP0 * (q11EdgeS005G013082P07LogY ^ 2)) = q11EdgeS005G013082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 0 q11EdgeS005G013082P07LogP0 q11EdgeS005G013082P07LogP1 q11EdgeS005G013082P07LogP0_exact hBridge19
theorem q11EdgeS005G013082P07LogP2_exact : (q11EdgeS005G013082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P07LogP2 := by
  have hBridge1 : q11EdgeS005G013082P07LogP2 = N3.frac (69276433859097843806809580929861994313564961) (168810178166241840340624085124124790974761288481) := by simp only [q11EdgeS005G013082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P07LogP1 = N3.frac (8323246593673519403281) (410865158131280146567441) := by simp only [q11EdgeS005G013082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge10 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge9.trans hBridge8
  have hInt11 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (168810178166241840340624085124124790974761288481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8323246593673519403281 : Int) * (8323246593673519403281 : Int) * (168810178166241840340624085124124790974761288481 : Int) = (69276433859097843806809580929861994313564961 : Int) * 410865158131280146567441 * 410865158131280146567441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P07LogP1 * (q11EdgeS005G013082P07LogY ^ 2)) = N3.frac (69276433859097843806809580929861994313564961) (168810178166241840340624085124124790974761288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168810178166241840340624085124124790974761288481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (168810178166241840340624085124124790974761288481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (69276433859097843806809580929861994313564961 : Int) * 168810178166241840340624085124124790974761288481 = (69276433859097843806809580929861994313564961 : Int) * 168810178166241840340624085124124790974761288481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P07LogP1 * (q11EdgeS005G013082P07LogY ^ 2)) = q11EdgeS005G013082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 1 q11EdgeS005G013082P07LogP1 q11EdgeS005G013082P07LogP2 q11EdgeS005G013082P07LogP1_exact hBridge19
theorem q11EdgeS005G013082P07LogP3_exact : (q11EdgeS005G013082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P07LogP3 := by
  have hBridge1 : q11EdgeS005G013082P07LogP3 = N3.frac (576604842139584992912889238467987746522839262851180760736550037041) (69358220546442528929501345933185237606497872972334284780443318522947121) := by simp only [q11EdgeS005G013082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P07LogP2 = N3.frac (69276433859097843806809580929861994313564961) (168810178166241840340624085124124790974761288481) := by simp only [q11EdgeS005G013082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge10 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge9.trans hBridge8
  have hInt11 : (168810178166241840340624085124124790974761288481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (69358220546442528929501345933185237606497872972334284780443318522947121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (69276433859097843806809580929861994313564961 : Int) * (8323246593673519403281 : Int) * (69358220546442528929501345933185237606497872972334284780443318522947121 : Int) = (576604842139584992912889238467987746522839262851180760736550037041 : Int) * 168810178166241840340624085124124790974761288481 * 410865158131280146567441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P07LogP2 * (q11EdgeS005G013082P07LogY ^ 2)) = N3.frac (576604842139584992912889238467987746522839262851180760736550037041) (69358220546442528929501345933185237606497872972334284780443318522947121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69358220546442528929501345933185237606497872972334284780443318522947121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (69358220546442528929501345933185237606497872972334284780443318522947121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (576604842139584992912889238467987746522839262851180760736550037041 : Int) * 69358220546442528929501345933185237606497872972334284780443318522947121 = (576604842139584992912889238467987746522839262851180760736550037041 : Int) * 69358220546442528929501345933185237606497872972334284780443318522947121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P07LogP2 * (q11EdgeS005G013082P07LogY ^ 2)) = q11EdgeS005G013082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 2 q11EdgeS005G013082P07LogP2 q11EdgeS005G013082P07LogP3 q11EdgeS005G013082P07LogP2_exact hBridge19
theorem q11EdgeS005G013082P07LogP4_exact : (q11EdgeS005G013082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P07LogP4 := by
  have hBridge1 : q11EdgeS005G013082P07LogP4 = N3.frac (4799224288233958171902922987600715324718575108871604315781043443053075866307452766931521) (28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361) := by simp only [q11EdgeS005G013082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P07LogP3 = N3.frac (576604842139584992912889238467987746522839262851180760736550037041) (69358220546442528929501345933185237606497872972334284780443318522947121) := by simp only [q11EdgeS005G013082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge10 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge9.trans hBridge8
  have hInt11 : (69358220546442528929501345933185237606497872972334284780443318522947121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (576604842139584992912889238467987746522839262851180760736550037041 : Int) * (8323246593673519403281 : Int) * (28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361 : Int) = (4799224288233958171902922987600715324718575108871604315781043443053075866307452766931521 : Int) * 69358220546442528929501345933185237606497872972334284780443318522947121 * 410865158131280146567441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P07LogP3 * (q11EdgeS005G013082P07LogY ^ 2)) = N3.frac (4799224288233958171902922987600715324718575108871604315781043443053075866307452766931521) (28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4799224288233958171902922987600715324718575108871604315781043443053075866307452766931521 : Int) * 28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361 = (4799224288233958171902922987600715324718575108871604315781043443053075866307452766931521 : Int) * 28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P07LogP3 * (q11EdgeS005G013082P07LogY ^ 2)) = q11EdgeS005G013082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 3 q11EdgeS005G013082P07LogP3 q11EdgeS005G013082P07LogP4 q11EdgeS005G013082P07LogP3_exact hBridge19
theorem q11EdgeS005G013082P07LogP5_exact : (q11EdgeS005G013082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P07LogP5 := by
  have hBridge1 : q11EdgeS005G013082P07LogP5 = N3.frac (39945127209318513020018529540549805381695300506123391552352448519386495893630675095158222948024763393309720401) (11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201) := by simp only [q11EdgeS005G013082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P07LogP4 = N3.frac (4799224288233958171902922987600715324718575108871604315781043443053075866307452766931521) (28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361) := by simp only [q11EdgeS005G013082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge10 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge9.trans hBridge8
  have hInt11 : (28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4799224288233958171902922987600715324718575108871604315781043443053075866307452766931521 : Int) * (8323246593673519403281 : Int) * (11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201 : Int) = (39945127209318513020018529540549805381695300506123391552352448519386495893630675095158222948024763393309720401 : Int) * 28496876252518313345533014361618865552051527881140351270300097779051511185826657501139303287361 * 410865158131280146567441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P07LogP4 * (q11EdgeS005G013082P07LogY ^ 2)) = N3.frac (39945127209318513020018529540549805381695300506123391552352448519386495893630675095158222948024763393309720401) (11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39945127209318513020018529540549805381695300506123391552352448519386495893630675095158222948024763393309720401 : Int) * 11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201 = (39945127209318513020018529540549805381695300506123391552352448519386495893630675095158222948024763393309720401 : Int) * 11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P07LogP4 * (q11EdgeS005G013082P07LogY ^ 2)) = q11EdgeS005G013082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 4 q11EdgeS005G013082P07LogP4 q11EdgeS005G013082P07LogP5 q11EdgeS005G013082P07LogP4_exact hBridge19
theorem q11EdgeS005G013082P07LogP6_exact : (q11EdgeS005G013082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P07LogP6 := by
  have hBridge1 : q11EdgeS005G013082P07LogP6 = N3.frac (332473143978815729587699208467160132213722650515042795612768702239087883795446471560553319086769682205230248639679019385098472035681) (4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641) := by simp only [q11EdgeS005G013082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P07LogP5 = N3.frac (39945127209318513020018529540549805381695300506123391552352448519386495893630675095158222948024763393309720401) (11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201) := by simp only [q11EdgeS005G013082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge10 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge9.trans hBridge8
  have hInt11 : (11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39945127209318513020018529540549805381695300506123391552352448519386495893630675095158222948024763393309720401 : Int) * (8323246593673519403281 : Int) * (4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641 : Int) = (332473143978815729587699208467160132213722650515042795612768702239087883795446471560553319086769682205230248639679019385098472035681 : Int) * 11708373567738458801750763541183371147140428895425201512328197375063892598921952908656210311409723929045019431389413201 * 410865158131280146567441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P07LogP5 * (q11EdgeS005G013082P07LogY ^ 2)) = N3.frac (332473143978815729587699208467160132213722650515042795612768702239087883795446471560553319086769682205230248639679019385098472035681) (4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (332473143978815729587699208467160132213722650515042795612768702239087883795446471560553319086769682205230248639679019385098472035681 : Int) * 4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641 = (332473143978815729587699208467160132213722650515042795612768702239087883795446471560553319086769682205230248639679019385098472035681 : Int) * 4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P07LogP5 * (q11EdgeS005G013082P07LogY ^ 2)) = q11EdgeS005G013082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07LogY ^ 2) 5 q11EdgeS005G013082P07LogP5 q11EdgeS005G013082P07LogP6 q11EdgeS005G013082P07LogP5_exact hBridge19
def q11EdgeS005G013082P07LogPositive : QI := ⟨((315126727071 : Rat) / 1099511627776), ((315126727117 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082P07LogPositive_exact : logPos q11EdgeS005G013082P07LogArgument q11EdgeS005G013082P07LogK = q11EdgeS005G013082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082P07LogArgument q11EdgeS005G013082P07LogK q11EdgeS005G013082P07LogDown q11EdgeS005G013082P07LogUp q11EdgeS005G013082P07LogY q11EdgeS005G013082P07LogH0 q11EdgeS005G013082P07LogP6 q11EdgeS005G013082P07LogPositive
    q11EdgeS005G013082P07LogDown_exact q11EdgeS005G013082P07LogUp_exact q11EdgeS005G013082P07LogY_exact q11EdgeS005G013082P07LogH0_exact q11EdgeS005G013082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P07LogDown = N3.frac (366109735785) (274877906944) := by simp only [q11EdgeS005G013082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P07LogUp = N3.frac (1464438943141) (1099511627776) := by simp only [q11EdgeS005G013082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P07LogY = N3.frac (91231828841) (640987642729) := by simp only [q11EdgeS005G013082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082P07LogH0 = N3.frac (5835263370659332933077168900194621834970506061865491302955322723765099166987401192940006824327233774777196185982087758964) (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495) := by simp only [q11EdgeS005G013082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P07LogP6 = N3.frac (332473143978815729587699208467160132213722650515042795612768702239087883795446471560553319086769682205230248639679019385098472035681) (4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641) := by simp only [q11EdgeS005G013082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (366109735785 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (640987642729 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 640987642729 ≤ (91231828841 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G013082P07LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (91231828841 : Int) * (5835263370659332933077168900194621834970506061865491302955322723765099166987401192940006824327233774777196185982087758964 : Int) * (3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855 : Int) = (532361749074149003469730780547403950836750557319265459715594080204455450291986263237701920178394146715467505349395833917644911480724 : Int) * 640987642729 * 5795644916030537106866627952885768717834512303235474748602457700656626836466366689784824104147813344877284618537759534495 := by decide +kernel
  have hBridge21 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogH0) = N3.frac (532361749074149003469730780547403950836750557319265459715594080204455450291986263237701920178394146715467505349395833917644911480724) (3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (532361749074149003469730780547403950836750557319265459715594080204455450291986263237701920178394146715467505349395833917644911480724 : Int) * (3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855 : Int) = (1064723498148298006939461561094807901673501114638530919431188160408910900583972526475403840356788293430935010698791667835289822961448 : Int) * 1 * 3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogH0)) = N3.frac (1064723498148298006939461561094807901673501114638530919431188160408910900583972526475403840356788293430935010698791667835289822961448) (3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3083511282045849695888752784238255340930422733581910342159597357450520345662290986250906719113444061637911728478608612796076998335293254447280880810041289 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91231828841 : Int) * (332473143978815729587699208467160132213722650515042795612768702239087883795446471560553319086769682205230248639679019385098472035681 : Int) * (3083511282045849695888752784238255340930422733581910342159597357450520345662290986250906719113444061637911728478608612796076998335293254447280880810041289 : Int) = (30332132965704466371623513685867131151461275283233244825134259956798159274383069948589774574178630074535529478891069377720024866689873836875721 : Int) * 640987642729 * 4810562757368962576296875105928849387564778557848057191543115061827649815423328037902017117956969258772825356332250361903024777048647362188641 := by decide +kernel
  have hBridge31 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) = N3.frac (30332132965704466371623513685867131151461275283233244825134259956798159274383069948589774574178630074535529478891069377720024866689873836875721) (3083511282045849695888752784238255340930422733581910342159597357450520345662290986250906719113444061637911728478608612796076998335293254447280880810041289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (640987642729 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (91231828841 : Int) * (91231828841 : Int) * (410865158131280146567441 : Int) = (8323246593673519403281 : Int) * 640987642729 * 640987642729 := by decide +kernel
  have hBridge36 : (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) = N3.frac (8323246593673519403281) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G013082P07LogY ^ 2) = (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogY) := pow_two q11EdgeS005G013082P07LogY
  have hBridge38 : (q11EdgeS005G013082P07LogY ^ 2) = N3.frac (8323246593673519403281) (410865158131280146567441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 410865158131280146567441 - (8323246593673519403281 : Int) * 1) * (410865158131280146567441 : Int) = (402541911537606627164160 : Int) * 1 * 410865158131280146567441 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2)) = N3.frac (402541911537606627164160) (410865158131280146567441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3083511282045849695888752784238255340930422733581910342159597357450520345662290986250906719113444061637911728478608612796076998335293254447280880810041289 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (410865158131280146567441 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3021045959136571687742641371370499800737160983923597847132922101836729605975936897636842989729242536106727825839737951097218568468681621826660207312240640 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (402541911537606627164160 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (30332132965704466371623513685867131151461275283233244825134259956798159274383069948589774574178630074535529478891069377720024866689873836875721 : Int) * 410865158131280146567441 * (3021045959136571687742641371370499800737160983923597847132922101836729605975936897636842989729242536106727825839737951097218568468681621826660207312240640 : Int) = (30332132965704466371623513685867131151461275283233244825134259956798159274383069948589774574178630074535529478891069377720024866689873836875721 : Int) * 3083511282045849695888752784238255340930422733581910342159597357450520345662290986250906719113444061637911728478608612796076998335293254447280880810041289 * (402541911537606627164160 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) / ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2))) = N3.frac (30332132965704466371623513685867131151461275283233244825134259956798159274383069948589774574178630074535529478891069377720024866689873836875721) (3021045959136571687742641371370499800737160983923597847132922101836729605975936897636842989729242536106727825839737951097218568468681621826660207312240640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3021045959136571687742641371370499800737160983923597847132922101836729605975936897636842989729242536106727825839737951097218568468681621826660207312240640 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1510522979568285843871320685685249900368580491961798923566461050918364802987968448818421494864621268053363912919868975548609284234340810913330103656120320 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (30332132965704466371623513685867131151461275283233244825134259956798159274383069948589774574178630074535529478891069377720024866689873836875721 : Int) * (1510522979568285843871320685685249900368580491961798923566461050918364802987968448818421494864621268053363912919868975548609284234340810913330103656120320 : Int) = (30332132965704466371623513685867131151461275283233244825134259956798159274383069948589774574178630074535529478891069377720024866689873836875721 : Int) * 1 * 3021045959136571687742641371370499800737160983923597847132922101836729605975936897636842989729242536106727825839737951097218568468681621826660207312240640 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) / ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2)))) = N3.frac (30332132965704466371623513685867131151461275283233244825134259956798159274383069948589774574178630074535529478891069377720024866689873836875721) (1510522979568285843871320685685249900368580491961798923566461050918364802987968448818421494864621268053363912919868975548609284234340810913330103656120320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G013082P07LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G013082P07LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G013082P07LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G013082P07LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1464438943141 : Int) * 274877906944 - (366109735785 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G013082P07LogUp - q11EdgeS005G013082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1464438943140 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (366109735785 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1464438943140 : Int) = (1 : Int) * 1099511627776 * (366109735785 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G013082P07LogUp - q11EdgeS005G013082P07LogDown) / q11EdgeS005G013082P07LogDown) = N3.frac (1) (1464438943140) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1510522979568285843871320685685249900368580491961798923566461050918364802987968448818421494864621268053363912919868975548609284234340810913330103656120320 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1064723498148298006939461561094807901673501114638530919431188160408910900583972526475403840356788293430935010698791667835289822961448 : Int) * 1510522979568285843871320685685249900368580491961798923566461050918364802987968448818421494864621268053363912919868975548609284234340810913330103656120320 - (30332132965704466371623513685867131151461275283233244825134259956798159274383069948589774574178630074535529478891069377720024866689873836875721 : Int) * 3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855) * (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) = (14286527739119814605892898105460369008135296333607996755676649250812189308205550583882551026794386388498073578905615466160041092225277537022580418491344663 : Int) * 3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855 * 1510522979568285843871320685685249900368580491961798923566461050918364802987968448818421494864621268053363912919868975548609284234340810913330103656120320 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) / ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2))))) = N3.frac (14286527739119814605892898105460369008135296333607996755676649250812189308205550583882551026794386388498073578905615466160041092225277537022580418491344663) (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G013082P07LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((14286527739119814605892898105460369008135296333607996755676649250812189308205550583882551026794386388498073578905615466160041092225277537022580418491344663 : Int) * 1 + (0 : Int) * 49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560) * (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) = (14286527739119814605892898105460369008135296333607996755676649250812189308205550583882551026794386388498073578905615466160041092225277537022580418491344663 : Int) * 49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) / ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2))))) + ((q11EdgeS005G013082P07LogK : Rat) * L2.lo)) = N3.frac (14286527739119814605892898105460369008135296333607996755676649250812189308205550583882551026794386388498073578905615466160041092225277537022580418491344663) (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1510522979568285843871320685685249900368580491961798923566461050918364802987968448818421494864621268053363912919868975548609284234340810913330103656120320 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1064723498148298006939461561094807901673501114638530919431188160408910900583972526475403840356788293430935010698791667835289822961448 : Int) * 1510522979568285843871320685685249900368580491961798923566461050918364802987968448818421494864621268053363912919868975548609284234340810913330103656120320 + (30332132965704466371623513685867131151461275283233244825134259956798159274383069948589774574178630074535529478891069377720024866689873836875721 : Int) * 3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855) * (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) = (14286527741121735381629392885987520911402526989604440924370043409271050465354229095991833643401311510393863163824960411766851671154799178224112091725142249 : Int) * 3714936772820727123910203410917307763455832782772255398915893248679824751359176960576501206755606067312779375414928458892994411436855 * 1510522979568285843871320685685249900368580491961798923566461050918364802987968448818421494864621268053363912919868975548609284234340810913330103656120320 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) / ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2))))) = N3.frac (14286527741121735381629392885987520911402526989604440924370043409271050465354229095991833643401311510393863163824960411766851671154799178224112091725142249) (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1464438943140 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((14286527741121735381629392885987520911402526989604440924370043409271050465354229095991833643401311510393863163824960411766851671154799178224112091725142249 : Int) * 1464438943140 + (1 : Int) * 49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560) * (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) = (14286527741155773849780801535946207766422468293507181629953939962133990615450670786620311502804304052237318870115664544076761909365199373126793820992542953 : Int) * 49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 * 1464438943140 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) / ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2))))) + ((q11EdgeS005G013082P07LogUp - q11EdgeS005G013082P07LogDown) / q11EdgeS005G013082P07LogDown)) = N3.frac (14286527741155773849780801535946207766422468293507181629953939962133990615450670786620311502804304052237318870115664544076761909365199373126793820992542953) (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G013082P07LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((14286527741155773849780801535946207766422468293507181629953939962133990615450670786620311502804304052237318870115664544076761909365199373126793820992542953 : Int) * 1 + (0 : Int) * 49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560) * (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Int) = (14286527741155773849780801535946207766422468293507181629953939962133990615450670786620311502804304052237318870115664544076761909365199373126793820992542953 : Int) * 49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) / ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2))))) + ((q11EdgeS005G013082P07LogUp - q11EdgeS005G013082P07LogDown) / q11EdgeS005G013082P07LogDown)) + ((q11EdgeS005G013082P07LogK : Rat) * L2.hi)) = N3.frac (14286527741155773849780801535946207766422468293507181629953939962133990615450670786620311502804304052237318870115664544076761909365199373126793820992542953) (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Nat) := by decide +kernel
  have hInt113 : (315126727071 : Int) * 49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 ≤ (14286527739119814605892898105460369008135296333607996755676649250812189308205550583882551026794386388498073578905615466160041092225277537022580418491344663 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (14286527739119814605892898105460369008135296333607996755676649250812189308205550583882551026794386388498073578905615466160041092225277537022580418491344663 : Int) * 1099511627776 < ((315126727071 : Int)+1) * 49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) / ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2))))) + ((q11EdgeS005G013082P07LogK : Rat) * L2.lo))) = N3.frac (315126727071) 1099511627776 := root129_rdn_cert (315126727071 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 : Nat) := by decide +kernel
  have hInt117 : ((315126727117 : Int)-1) * 49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 < (14286527741155773849780801535946207766422468293507181629953939962133990615450670786620311502804304052237318870115664544076761909365199373126793820992542953 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (14286527741155773849780801535946207766422468293507181629953939962133990615450670786620311502804304052237318870115664544076761909365199373126793820992542953 : Int) * 1099511627776 ≤ (315126727117 : Int) * 49847258325753432847753582627613246712163156234739364477693214680306038498602958811007909330532501845761009126355676193104106379733246760139893420651970560 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) / ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2))))) + ((q11EdgeS005G013082P07LogUp - q11EdgeS005G013082P07LogDown) / q11EdgeS005G013082P07LogDown)) + ((q11EdgeS005G013082P07LogK : Rat) * L2.hi))) = N3.frac (315126727117) 1099511627776 := root129_rup_cert (315126727117 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G013082P07LogPositive.lo = N3.frac (315126727071) (1099511627776) := by simp only [q11EdgeS005G013082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G013082P07LogPositive.hi = N3.frac (315126727117) (1099511627776) := by simp only [q11EdgeS005G013082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (315126727071 : Int) * 1099511627776 = (315126727071 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) / ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2))))) + ((q11EdgeS005G013082P07LogK : Rat) * L2.lo))) = q11EdgeS005G013082P07LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (315126727117 : Int) * 1099511627776 = (315126727117 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P07LogY * q11EdgeS005G013082P07LogP6) / ((1 : Rat) - (q11EdgeS005G013082P07LogY ^ 2))))) + ((q11EdgeS005G013082P07LogUp - q11EdgeS005G013082P07LogDown) / q11EdgeS005G013082P07LogDown)) + ((q11EdgeS005G013082P07LogK : Rat) * L2.hi))) = q11EdgeS005G013082P07LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G013082P07LogValue : QI := ⟨((315126727071 : Rat) / 1099511627776), ((315126727117 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082P07LogValue_exact : logI q11EdgeS005G013082P07LogArgument = q11EdgeS005G013082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082P07LogArgument q11EdgeS005G013082P07LogK q11EdgeS005G013082P07LogPositive q11EdgeS005G013082P07LogValue q11EdgeS005G013082P07LogK_exact q11EdgeS005G013082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P07LogArgument = N3.frac (944894371107211575204101110955892367049) (709433706962420840907786195077250390625) := by simp only [q11EdgeS005G013082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (709433706962420840907786195077250390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 709433706962420840907786195077250390625 < (944894371107211575204101110955892367049 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P07LogPositive.lo = N3.frac (315126727071) (1099511627776) := by simp only [q11EdgeS005G013082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082P07LogPositive.hi = N3.frac (315126727117) (1099511627776) := by simp only [q11EdgeS005G013082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082P07LogValue.lo = N3.frac (315126727071) (1099511627776) := by simp only [q11EdgeS005G013082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082P07LogValue.hi = N3.frac (315126727117) (1099511627776) := by simp only [q11EdgeS005G013082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (315126727071 : Int) * 1099511627776 = (315126727071 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P07LogPositive.lo = q11EdgeS005G013082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (315126727117 : Int) * 1099511627776 = (315126727117 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082P07LogPositive.hi = q11EdgeS005G013082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082P07AtanMagnitude : Rat := ((8998406045764134493 : Rat) / 29392568103906250000)
def q11EdgeS005G013082P07AtanReduced : Rat := ((8998406045764134493 : Rat) / 29392568103906250000)
def q11EdgeS005G013082P07AtanRatio : Rat := ((6601056079150287972 : Rat) / 126568678461389134493)
def q11EdgeS005G013082P07AtanDown : Rat := ((57343870559 : Rat) / 1099511627776)
def q11EdgeS005G013082P07AtanUp : Rat := ((1791995955 : Rat) / 34359738368)
def q11EdgeS005G013082P07AtanIndex : Nat := 1
theorem q11EdgeS005G013082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082P07AtanArgument = q11EdgeS005G013082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082P07AtanArgument = N3.frac (-8998406045764134493) (29392568103906250000) := by simp only [q11EdgeS005G013082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (29392568103906250000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-8998406045764134493 : Int) * 1 < (0 : Int) * 29392568103906250000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G013082P07AtanArgument) = N3.frac (8998406045764134493) (29392568103906250000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-8998406045764134493) (29392568103906250000))
  have hBridge8 : q11EdgeS005G013082P07AtanMagnitude = N3.frac (8998406045764134493) (29392568103906250000) := by simp only [q11EdgeS005G013082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (29392568103906250000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (29392568103906250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8998406045764134493 : Int) * 29392568103906250000 = (8998406045764134493 : Int) * 29392568103906250000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G013082P07AtanArgument) = q11EdgeS005G013082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G013082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082P07AtanMagnitude = q11EdgeS005G013082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G013082P07AtanMagnitude = N3.frac (8998406045764134493) (29392568103906250000) := by simp only [q11EdgeS005G013082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (29392568103906250000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (8998406045764134493 : Int) * 1 ≤ (1 : Int) * 29392568103906250000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P07AtanReduced = N3.frac (8998406045764134493) (29392568103906250000) := by simp only [q11EdgeS005G013082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (29392568103906250000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (29392568103906250000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8998406045764134493 : Int) * 29392568103906250000 = (8998406045764134493 : Int) * 29392568103906250000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P07AtanMagnitude = q11EdgeS005G013082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P07AtanIndex_exact : atIdx q11EdgeS005G013082P07AtanReduced = q11EdgeS005G013082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G013082P07AtanReduced = N3.frac (8998406045764134493) (29392568103906250000) := by simp only [q11EdgeS005G013082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (29392568103906250000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 29392568103906250000 ≤ (8998406045764134493 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (29392568103906250000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8998406045764134493 : Int) * 8 < (3 : Int) * 29392568103906250000 := by decide +kernel
  have hBridge25 : q11EdgeS005G013082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G013082P07AtanIndex]
theorem q11EdgeS005G013082P07AtanRatio_exact : (q11EdgeS005G013082P07AtanReduced - (q11EdgeS005G013082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082P07AtanReduced * ((q11EdgeS005G013082P07AtanIndex : Rat) / 4)) = q11EdgeS005G013082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G013082P07AtanReduced = N3.frac (8998406045764134493) (29392568103906250000) := by simp only [q11EdgeS005G013082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G013082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G013082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29392568103906250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29392568103906250000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8998406045764134493 : Int) * 4 - (1 : Int) * 29392568103906250000) * (29392568103906250000 : Int) = (1650264019787571993 : Int) * 29392568103906250000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082P07AtanReduced - ((q11EdgeS005G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1650264019787571993) (29392568103906250000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29392568103906250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8998406045764134493 : Int) * (1 : Int) * (117570272415625000000 : Int) = (8998406045764134493 : Int) * 29392568103906250000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P07AtanReduced * ((q11EdgeS005G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (8998406045764134493) (117570272415625000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 117570272415625000000 + (8998406045764134493 : Int) * 1) * (117570272415625000000 : Int) = (126568678461389134493 : Int) * 1 * 117570272415625000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082P07AtanReduced * ((q11EdgeS005G013082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (126568678461389134493) (117570272415625000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29392568103906250000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (126568678461389134493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (126568678461389134493 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1650264019787571993 : Int) * 117570272415625000000 * (126568678461389134493 : Int) = (6601056079150287972 : Int) * 29392568103906250000 * (126568678461389134493 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082P07AtanReduced - ((q11EdgeS005G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P07AtanReduced * ((q11EdgeS005G013082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6601056079150287972) (126568678461389134493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082P07AtanRatio = N3.frac (6601056079150287972) (126568678461389134493) := by simp only [q11EdgeS005G013082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (126568678461389134493 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (126568678461389134493 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (6601056079150287972 : Int) * 126568678461389134493 = (6601056079150287972 : Int) * 126568678461389134493 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082P07AtanReduced - ((q11EdgeS005G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P07AtanReduced * ((q11EdgeS005G013082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082P07AtanDown_exact : rdn q11EdgeS005G013082P07AtanRatio = q11EdgeS005G013082P07AtanDown := by
  have hBridge1 : q11EdgeS005G013082P07AtanRatio = N3.frac (6601056079150287972) (126568678461389134493) := by simp only [q11EdgeS005G013082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (126568678461389134493 : Nat) := by decide +kernel
  have hInt3 : (57343870559 : Int) * 126568678461389134493 ≤ (6601056079150287972 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6601056079150287972 : Int) * 1099511627776 < ((57343870559 : Int)+1) * 126568678461389134493 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082P07AtanRatio) = N3.frac (57343870559) 1099511627776 := root129_rdn_cert (57343870559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (57343870559 : Int) * 1099511627776 = (57343870559 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082P07AtanRatio) = q11EdgeS005G013082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082P07AtanUp_exact : rup q11EdgeS005G013082P07AtanRatio = q11EdgeS005G013082P07AtanUp := by
  have hBridge1 : q11EdgeS005G013082P07AtanRatio = N3.frac (6601056079150287972) (126568678461389134493) := by simp only [q11EdgeS005G013082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (126568678461389134493 : Nat) := by decide +kernel
  have hInt3 : ((57343870560 : Int)-1) * 126568678461389134493 < (6601056079150287972 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6601056079150287972 : Int) * 1099511627776 ≤ (57343870560 : Int) * 126568678461389134493 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082P07AtanRatio) = N3.frac (57343870560) 1099511627776 := root129_rup_cert (57343870560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P07AtanUp = N3.frac (1791995955) (34359738368) := by simp only [q11EdgeS005G013082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (57343870560 : Int) * 34359738368 = (1791995955 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082P07AtanRatio) = q11EdgeS005G013082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082P07AtanH0 : Rat := ((8939396543653635635498672001040543006139613628113093657446753652441993689598313065667042462950217115997307121830721615664133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G013082P07AtanH1 : Rat := ((2463046531956558783850945898326346469221640306498458943306795686868101814498461356536832763963609147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G013082P07AtanH2 : Rat := ((1222051124738000495961086425411143344100509230089077187133433537517572463493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G013082P07AtanH3 : Rat := ((144383242573770562472832437070588790371503692177855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G013082P07AtanH4 : Rat := ((13268589140344734799015607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G013082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P07AtanP1 : Rat := ((3288319490687346972481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G013082P07AtanP2 : Rat := ((10813045072834292992475977769958796571295361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G013082P07AtanP3 : Rat := ((35556746866681788981642426483934724294637146818279919651789960641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G013082P07AtanP4 : Rat := ((116921943747145980646489053804963551716466978888887629156599545602786958269101500120321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G013082P07AtanP5 : Rat := ((384476706512789704086207334080232376103829331344614184228424001125390714305079039596186693552088096575886401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G013082P07AtanP6 : Rat := ((1264282247741285218429040195046051831780938110358086749939224411298821035833947056230448529753838662772974993491488950396329130881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G013082P07AtanH6_exact : hsum (-q11EdgeS005G013082P07AtanDown ^ 2) 6 0 = q11EdgeS005G013082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge8 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (-3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082P07AtanH5_exact : hsum (-q11EdgeS005G013082P07AtanDown ^ 2) 5 1 = q11EdgeS005G013082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge8 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (-3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3288319490687346972481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH6)) = q11EdgeS005G013082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P07AtanDown ^ 2) 5 0 q11EdgeS005G013082P07AtanH6 q11EdgeS005G013082P07AtanH5 q11EdgeS005G013082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_601a1a46aa98d255 : q11EdgeS005G013082P07AtanH4 = N3.frac (13268589140344734799015607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanH4_exact : hsum (-q11EdgeS005G013082P07AtanDown ^ 2) 4 2 = q11EdgeS005G013082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge8 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (-3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P07AtanH4 = N3.frac (13268589140344734799015607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_601a1a46aa98d255
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3288319490687346972481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3288319490687346972481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH5) = N3.frac (-3288319490687346972481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3288319490687346972481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268589140344734799015607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH5)) = N3.frac (13268589140344734799015607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268589140344734799015607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268589140344734799015607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH5)) = q11EdgeS005G013082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P07AtanDown ^ 2) 4 1 q11EdgeS005G013082P07AtanH5 q11EdgeS005G013082P07AtanH4 q11EdgeS005G013082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4533875494cc6959 : q11EdgeS005G013082P07AtanH3 = N3.frac (144383242573770562472832437070588790371503692177855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanH3_exact : hsum (-q11EdgeS005G013082P07AtanDown ^ 2) 3 3 = q11EdgeS005G013082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge8 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (-3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P07AtanH3 = N3.frac (144383242573770562472832437070588790371503692177855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4533875494cc6959
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P07AtanH4 = N3.frac (13268589140344734799015607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_601a1a46aa98d255
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3288319490687346972481 : Int) * (13268589140344734799015607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-43631360284118061333194481189032653490518510967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH4) = N3.frac (-43631360284118061333194481189032653490518510967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-43631360284118061333194481189032653490518510967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144383242573770562472832437070588790371503692177855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH4)) = N3.frac (144383242573770562472832437070588790371503692177855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144383242573770562472832437070588790371503692177855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144383242573770562472832437070588790371503692177855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH4)) = q11EdgeS005G013082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P07AtanDown ^ 2) 3 2 q11EdgeS005G013082P07AtanH4 q11EdgeS005G013082P07AtanH3 q11EdgeS005G013082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8702b9c9c73fd36b : q11EdgeS005G013082P07AtanH2 = N3.frac (1222051124738000495961086425411143344100509230089077187133433537517572463493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanH2_exact : hsum (-q11EdgeS005G013082P07AtanDown ^ 2) 2 4 = q11EdgeS005G013082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge8 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (-3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P07AtanH2 = N3.frac (1222051124738000495961086425411143344100509230089077187133433537517572463493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8702b9c9c73fd36b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P07AtanH3 = N3.frac (144383242573770562472832437070588790371503692177855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4533875494cc6959
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3288319490687346972481 : Int) * (144383242573770562472832437070588790371503692177855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-474778230683968888027748520739837473587422089145350168967911995642608255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH3) = N3.frac (-474778230683968888027748520739837473587422089145350168967911995642608255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-474778230683968888027748520739837473587422089145350168967911995642608255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222051124738000495961086425411143344100509230089077187133433537517572463493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH3)) = N3.frac (1222051124738000495961086425411143344100509230089077187133433537517572463493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222051124738000495961086425411143344100509230089077187133433537517572463493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222051124738000495961086425411143344100509230089077187133433537517572463493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH3)) = q11EdgeS005G013082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P07AtanDown ^ 2) 2 3 q11EdgeS005G013082P07AtanH3 q11EdgeS005G013082P07AtanH2 q11EdgeS005G013082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee80b985118a02f2 : q11EdgeS005G013082P07AtanH1 = N3.frac (2463046531956558783850945898326346469221640306498458943306795686868101814498461356536832763963609147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanH1_exact : hsum (-q11EdgeS005G013082P07AtanDown ^ 2) 1 5 = q11EdgeS005G013082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge8 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (-3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P07AtanH1 = N3.frac (2463046531956558783850945898326346469221640306498458943306795686868101814498461356536832763963609147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee80b985118a02f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P07AtanH2 = N3.frac (1222051124738000495961086425411143344100509230089077187133433537517572463493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8702b9c9c73fd36b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3288319490687346972481 : Int) * (1222051124738000495961086425411143344100509230089077187133433537517572463493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4018494532092361315304172299486223144483416823475005982037370166561968778178478739688446448136133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH2) = N3.frac (-4018494532092361315304172299486223144483416823475005982037370166561968778178478739688446448136133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4018494532092361315304172299486223144483416823475005982037370166561968778178478739688446448136133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463046531956558783850945898326346469221640306498458943306795686868101814498461356536832763963609147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH2)) = N3.frac (2463046531956558783850945898326346469221640306498458943306795686868101814498461356536832763963609147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463046531956558783850945898326346469221640306498458943306795686868101814498461356536832763963609147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463046531956558783850945898326346469221640306498458943306795686868101814498461356536832763963609147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH2)) = q11EdgeS005G013082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P07AtanDown ^ 2) 1 4 q11EdgeS005G013082P07AtanH2 q11EdgeS005G013082P07AtanH1 q11EdgeS005G013082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_39f1edbe5ecc2148 : q11EdgeS005G013082P07AtanH0 = N3.frac (8939396543653635635498672001040543006139613628113093657446753652441993689598313065667042462950217115997307121830721615664133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanH0_exact : hsum (-q11EdgeS005G013082P07AtanDown ^ 2) 0 6 = q11EdgeS005G013082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge8 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (-3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P07AtanH0 = N3.frac (8939396543653635635498672001040543006139613628113093657446753652441993689598313065667042462950217115997307121830721615664133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39f1edbe5ecc2148
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P07AtanH1 = N3.frac (2463046531956558783850945898326346469221640306498458943306795686868101814498461356536832763963609147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee80b985118a02f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3288319490687346972481 : Int) * (2463046531956558783850945898326346469221640306498458943306795686868101814498461356536832763963609147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8099283917502627659087929949893138412816944040165814511481017971350320690041673724678686165460469928097369054848448883707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH1) = N3.frac (-8099283917502627659087929949893138412816944040165814511481017971350320690041673724678686165460469928097369054848448883707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8099283917502627659087929949893138412816944040165814511481017971350320690041673724678686165460469928097369054848448883707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939396543653635635498672001040543006139613628113093657446753652441993689598313065667042462950217115997307121830721615664133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH1)) = N3.frac (8939396543653635635498672001040543006139613628113093657446753652441993689598313065667042462950217115997307121830721615664133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939396543653635635498672001040543006139613628113093657446753652441993689598313065667042462950217115997307121830721615664133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939396543653635635498672001040543006139613628113093657446753652441993689598313065667042462950217115997307121830721615664133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P07AtanDown ^ 2)) * q11EdgeS005G013082P07AtanH1)) = q11EdgeS005G013082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P07AtanDown ^ 2) 0 5 q11EdgeS005G013082P07AtanH1 q11EdgeS005G013082P07AtanH0 q11EdgeS005G013082P07AtanH1_exact hBridge33
theorem q11EdgeS005G013082P07AtanP0_exact : (q11EdgeS005G013082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G013082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e2042eec94220f99 : q11EdgeS005G013082P07AtanP1 = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanP1_exact : (q11EdgeS005G013082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G013082P07AtanP1 = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2042eec94220f99
  have hBridge2 : q11EdgeS005G013082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge10 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3288319490687346972481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P07AtanP0 * (q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3288319490687346972481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3288319490687346972481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P07AtanP0 * (q11EdgeS005G013082P07AtanDown ^ 2)) = q11EdgeS005G013082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07AtanDown ^ 2) 0 q11EdgeS005G013082P07AtanP0 q11EdgeS005G013082P07AtanP1 q11EdgeS005G013082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a07bc6fd9c76c103 : q11EdgeS005G013082P07AtanP2 = N3.frac (10813045072834292992475977769958796571295361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanP2_exact : (q11EdgeS005G013082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G013082P07AtanP2 = N3.frac (10813045072834292992475977769958796571295361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a07bc6fd9c76c103
  have hBridge2 : q11EdgeS005G013082P07AtanP1 = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2042eec94220f99
  have hBridge3 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge10 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3288319490687346972481 : Int) * (3288319490687346972481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10813045072834292992475977769958796571295361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P07AtanP1 * (q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (10813045072834292992475977769958796571295361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10813045072834292992475977769958796571295361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10813045072834292992475977769958796571295361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P07AtanP1 * (q11EdgeS005G013082P07AtanDown ^ 2)) = q11EdgeS005G013082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07AtanDown ^ 2) 1 q11EdgeS005G013082P07AtanP1 q11EdgeS005G013082P07AtanP2 q11EdgeS005G013082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_139795322bd928c4 : q11EdgeS005G013082P07AtanP3 = N3.frac (35556746866681788981642426483934724294637146818279919651789960641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanP3_exact : (q11EdgeS005G013082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G013082P07AtanP3 = N3.frac (35556746866681788981642426483934724294637146818279919651789960641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_139795322bd928c4
  have hBridge2 : q11EdgeS005G013082P07AtanP2 = N3.frac (10813045072834292992475977769958796571295361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a07bc6fd9c76c103
  have hBridge3 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge10 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10813045072834292992475977769958796571295361 : Int) * (3288319490687346972481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (35556746866681788981642426483934724294637146818279919651789960641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P07AtanP2 * (q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (35556746866681788981642426483934724294637146818279919651789960641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35556746866681788981642426483934724294637146818279919651789960641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (35556746866681788981642426483934724294637146818279919651789960641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P07AtanP2 * (q11EdgeS005G013082P07AtanDown ^ 2)) = q11EdgeS005G013082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07AtanDown ^ 2) 2 q11EdgeS005G013082P07AtanP2 q11EdgeS005G013082P07AtanP3 q11EdgeS005G013082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80091ce757bf7f6c : q11EdgeS005G013082P07AtanP4 = N3.frac (116921943747145980646489053804963551716466978888887629156599545602786958269101500120321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanP4_exact : (q11EdgeS005G013082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G013082P07AtanP4 = N3.frac (116921943747145980646489053804963551716466978888887629156599545602786958269101500120321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80091ce757bf7f6c
  have hBridge2 : q11EdgeS005G013082P07AtanP3 = N3.frac (35556746866681788981642426483934724294637146818279919651789960641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_139795322bd928c4
  have hBridge3 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge10 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35556746866681788981642426483934724294637146818279919651789960641 : Int) * (3288319490687346972481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (116921943747145980646489053804963551716466978888887629156599545602786958269101500120321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P07AtanP3 * (q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (116921943747145980646489053804963551716466978888887629156599545602786958269101500120321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116921943747145980646489053804963551716466978888887629156599545602786958269101500120321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (116921943747145980646489053804963551716466978888887629156599545602786958269101500120321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P07AtanP3 * (q11EdgeS005G013082P07AtanDown ^ 2)) = q11EdgeS005G013082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07AtanDown ^ 2) 3 q11EdgeS005G013082P07AtanP3 q11EdgeS005G013082P07AtanP4 q11EdgeS005G013082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6f7fe0cf1884e25a : q11EdgeS005G013082P07AtanP5 = N3.frac (384476706512789704086207334080232376103829331344614184228424001125390714305079039596186693552088096575886401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanP5_exact : (q11EdgeS005G013082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G013082P07AtanP5 = N3.frac (384476706512789704086207334080232376103829331344614184228424001125390714305079039596186693552088096575886401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f7fe0cf1884e25a
  have hBridge2 : q11EdgeS005G013082P07AtanP4 = N3.frac (116921943747145980646489053804963551716466978888887629156599545602786958269101500120321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80091ce757bf7f6c
  have hBridge3 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge10 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116921943747145980646489053804963551716466978888887629156599545602786958269101500120321 : Int) * (3288319490687346972481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (384476706512789704086207334080232376103829331344614184228424001125390714305079039596186693552088096575886401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P07AtanP4 * (q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (384476706512789704086207334080232376103829331344614184228424001125390714305079039596186693552088096575886401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384476706512789704086207334080232376103829331344614184228424001125390714305079039596186693552088096575886401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (384476706512789704086207334080232376103829331344614184228424001125390714305079039596186693552088096575886401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P07AtanP4 * (q11EdgeS005G013082P07AtanDown ^ 2)) = q11EdgeS005G013082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07AtanDown ^ 2) 4 q11EdgeS005G013082P07AtanP4 q11EdgeS005G013082P07AtanP5 q11EdgeS005G013082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa985d7c891cc0cf : q11EdgeS005G013082P07AtanP6 = N3.frac (1264282247741285218429040195046051831780938110358086749939224411298821035833947056230448529753838662772974993491488950396329130881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanP6_exact : (q11EdgeS005G013082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G013082P07AtanP6 = N3.frac (1264282247741285218429040195046051831780938110358086749939224411298821035833947056230448529753838662772974993491488950396329130881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa985d7c891cc0cf
  have hBridge2 : q11EdgeS005G013082P07AtanP5 = N3.frac (384476706512789704086207334080232376103829331344614184228424001125390714305079039596186693552088096575886401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f7fe0cf1884e25a
  have hBridge3 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57343870559 : Int) * (57343870559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3288319490687346972481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P07AtanDown ^ 2) = (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanDown) := pow_two q11EdgeS005G013082P07AtanDown
  have hBridge10 : (q11EdgeS005G013082P07AtanDown ^ 2) = N3.frac (3288319490687346972481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384476706512789704086207334080232376103829331344614184228424001125390714305079039596186693552088096575886401 : Int) * (3288319490687346972481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1264282247741285218429040195046051831780938110358086749939224411298821035833947056230448529753838662772974993491488950396329130881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P07AtanP5 * (q11EdgeS005G013082P07AtanDown ^ 2)) = N3.frac (1264282247741285218429040195046051831780938110358086749939224411298821035833947056230448529753838662772974993491488950396329130881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1264282247741285218429040195046051831780938110358086749939224411298821035833947056230448529753838662772974993491488950396329130881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1264282247741285218429040195046051831780938110358086749939224411298821035833947056230448529753838662772974993491488950396329130881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P07AtanP5 * (q11EdgeS005G013082P07AtanDown ^ 2)) = q11EdgeS005G013082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P07AtanDown ^ 2) 5 q11EdgeS005G013082P07AtanP5 q11EdgeS005G013082P07AtanP6 q11EdgeS005G013082P07AtanP5_exact hBridge19
def q11EdgeS005G013082P07AtanSeries : QI := ⟨((8056347883934222852108020029830082562208052745841695558211502192041468941597580671890166097441028391063280967540623136035620521348652669228548416059754799500201 : Rat) / (45045 * 2 ^ 520)), ((8056347884074842517973948222001226332675897262393482511108980904203712897780553847387216338604700610503665268863289511310275391407260312454697106778539713557591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G013082P07AtanShifted : QI := ⟨((4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G013082P07AtanPositive : QI := ⟨((4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G013082P07AtanValue : QI := ⟨((-326648851485 : Rat) / 1099511627776), ((-326648851483 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f991a20279f473ad : q11EdgeS005G013082P07AtanSeries.lo = N3.frac (8056347883934222852108020029830082562208052745841695558211502192041468941597580671890166097441028391063280967540623136035620521348652669228548416059754799500201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0288df79d89a35cc : q11EdgeS005G013082P07AtanSeries.hi = N3.frac (8056347884074842517973948222001226332675897262393482511108980904203712897780553847387216338604700610503665268863289511310275391407260312454697106778539713557591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanSeries_exact : atser q11EdgeS005G013082P07AtanRatio = q11EdgeS005G013082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082P07AtanRatio q11EdgeS005G013082P07AtanDown q11EdgeS005G013082P07AtanUp q11EdgeS005G013082P07AtanH0 q11EdgeS005G013082P07AtanP6 q11EdgeS005G013082P07AtanSeries
    q11EdgeS005G013082P07AtanDown_exact q11EdgeS005G013082P07AtanUp_exact q11EdgeS005G013082P07AtanH0_exact q11EdgeS005G013082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P07AtanDown = N3.frac (57343870559) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P07AtanUp = N3.frac (1791995955) (34359738368) := by simp only [q11EdgeS005G013082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P07AtanH0 = N3.frac (8939396543653635635498672001040543006139613628113093657446753652441993689598313065667042462950217115997307121830721615664133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39f1edbe5ecc2148
  have hBridge7 : q11EdgeS005G013082P07AtanP6 = N3.frac (1264282247741285218429040195046051831780938110358086749939224411298821035833947056230448529753838662772974993491488950396329130881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa985d7c891cc0cf
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57343870559 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G013082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (57343870559 : Int) * (8939396543653635635498672001040543006139613628113093657446753652441993689598313065667042462950217115997307121830721615664133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (512619598274846074811785552644066411455142746172789606105670527880394160392220489142369349987773803560695867786829743438207389570960347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanH0) = N3.frac (512619598274846074811785552644066411455142746172789606105670527880394160392220489142369349987773803560695867786829743438207389570960347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57343870559 : Int) * (1264282247741285218429040195046051831780938110358086749939224411298821035833947056230448529753838662772974993491488950396329130881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (72498837564517829685894922271328909285650957443964183727407885758372570548168160610537934964715984411423130030119809839705869430001033632479 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanP6) = N3.frac (72498837564517829685894922271328909285650957443964183727407885758372570548168160610537934964715984411423130030119809839705869430001033632479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (72498837564517829685894922271328909285650957443964183727407885758372570548168160610537934964715984411423130030119809839705869430001033632479 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (72498837564517829685894922271328909285650957443964183727407885758372570548168160610537934964715984411423130030119809839705869430001033632479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanP6) / (13 : Rat)) = N3.frac (72498837564517829685894922271328909285650957443964183727407885758372570548168160610537934964715984411423130030119809839705869430001033632479) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((512619598274846074811785552644066411455142746172789606105670527880394160392220489142369349987773803560695867786829743438207389570960347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (72498837564517829685894922271328909285650957443964183727407885758372570548168160610537934964715984411423130030119809839705869430001033632479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8056347883934222852108020029830082562208052745841695558211502192041468941597580671890166097441028391063280967540623136035620521348652669228548416059754799500201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanH0) - ((q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanP6) / (13 : Rat))) = N3.frac (8056347883934222852108020029830082562208052745841695558211502192041468941597580671890166097441028391063280967540623136035620521348652669228548416059754799500201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((512619598274846074811785552644066411455142746172789606105670527880394160392220489142369349987773803560695867786829743438207389570960347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (72498837564517829685894922271328909285650957443964183727407885758372570548168160610537934964715984411423130030119809839705869430001033632479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8056347883934223354524964351938642285459864086151036907772637278713262172534228977412079996246381422091170273022395107197911630078934858390223565966917872579671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanH0) + ((q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanP6) / (13 : Rat))) = N3.frac (8056347883934223354524964351938642285459864086151036907772637278713262172534228977412079996246381422091170273022395107197911630078934858390223565966917872579671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1791995955 : Int) * 1099511627776 - (57343870559 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G013082P07AtanUp - q11EdgeS005G013082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8056347883934223354524964351938642285459864086151036907772637278713262172534228977412079996246381422091170273022395107197911630078934858390223565966917872579671 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8056347884074842517973948222001226332675897262393482511108980904203712897780553847387216338604700610503665268863289511310275391407260312454697106778539713557591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanH0) + ((q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P07AtanUp - q11EdgeS005G013082P07AtanDown)) = N3.frac (8056347884074842517973948222001226332675897262393482511108980904203712897780553847387216338604700610503665268863289511310275391407260312454697106778539713557591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G013082P07AtanSeries.lo = N3.frac (8056347883934222852108020029830082562208052745841695558211502192041468941597580671890166097441028391063280967540623136035620521348652669228548416059754799500201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f991a20279f473ad
  have hBridge52 : q11EdgeS005G013082P07AtanSeries.hi = N3.frac (8056347884074842517973948222001226332675897262393482511108980904203712897780553847387216338604700610503665268863289511310275391407260312454697106778539713557591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0288df79d89a35cc
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8056347883934222852108020029830082562208052745841695558211502192041468941597580671890166097441028391063280967540623136035620521348652669228548416059754799500201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8056347883934222852108020029830082562208052745841695558211502192041468941597580671890166097441028391063280967540623136035620521348652669228548416059754799500201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanH0) - ((q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanP6) / (13 : Rat))) = q11EdgeS005G013082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8056347884074842517973948222001226332675897262393482511108980904203712897780553847387216338604700610503665268863289511310275391407260312454697106778539713557591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8056347884074842517973948222001226332675897262393482511108980904203712897780553847387216338604700610503665268863289511310275391407260312454697106778539713557591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanH0) + ((q11EdgeS005G013082P07AtanDown * q11EdgeS005G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P07AtanUp - q11EdgeS005G013082P07AtanDown)) = q11EdgeS005G013082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2532d237b9c6a368 : q11EdgeS005G013082P07AtanShifted.lo = N3.frac (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ddeaab6e67c8603 : q11EdgeS005G013082P07AtanShifted.hi = N3.frac (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanShifted_exact : atanS q11EdgeS005G013082P07AtanReduced = q11EdgeS005G013082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082P07AtanReduced q11EdgeS005G013082P07AtanRatio q11EdgeS005G013082P07AtanIndex q11EdgeS005G013082P07AtanSeries q11EdgeS005G013082P07AtanShifted
    q11EdgeS005G013082P07AtanIndex_exact q11EdgeS005G013082P07AtanRatio_exact q11EdgeS005G013082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P07AtanSeries.lo = N3.frac (8056347883934222852108020029830082562208052745841695558211502192041468941597580671890166097441028391063280967540623136035620521348652669228548416059754799500201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f991a20279f473ad
  have hBridge9 : q11EdgeS005G013082P07AtanSeries.hi = N3.frac (8056347884074842517973948222001226332675897262393482511108980904203712897780553847387216338604700610503665268863289511310275391407260312454697106778539713557591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0288df79d89a35cc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8056347883934222852108020029830082562208052745841695558211502192041468941597580671890166097441028391063280967540623136035620521348652669228548416059754799500201 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G013082P07AtanSeries.lo) = N3.frac (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8056347884074842517973948222001226332675897262393482511108980904203712897780553847387216338604700610503665268863289511310275391407260312454697106778539713557591 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G013082P07AtanSeries.hi) = N3.frac (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082P07AtanShifted.lo = N3.frac (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2532d237b9c6a368
  have hBridge21 : q11EdgeS005G013082P07AtanShifted.hi = N3.frac (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ddeaab6e67c8603
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G013082P07AtanSeries.lo) = q11EdgeS005G013082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G013082P07AtanSeries.hi) = q11EdgeS005G013082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cd1ef0ba573b3193 : q11EdgeS005G013082P07AtanPositive.lo = N3.frac (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d2ec99fe73c20e0 : q11EdgeS005G013082P07AtanPositive.hi = N3.frac (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P07AtanPositive_exact : atanP q11EdgeS005G013082P07AtanMagnitude = q11EdgeS005G013082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082P07AtanMagnitude q11EdgeS005G013082P07AtanReduced q11EdgeS005G013082P07AtanShifted q11EdgeS005G013082P07AtanPositive
    q11EdgeS005G013082P07AtanReduced_exact q11EdgeS005G013082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P07AtanMagnitude = N3.frac (8998406045764134493) (29392568103906250000) := by simp only [q11EdgeS005G013082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (29392568103906250000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (8998406045764134493 : Int) * 1 ≤ (1 : Int) * 29392568103906250000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P07AtanShifted.lo = N3.frac (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2532d237b9c6a368
  have hBridge10 : q11EdgeS005G013082P07AtanShifted.hi = N3.frac (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ddeaab6e67c8603
  have hBridge11 : q11EdgeS005G013082P07AtanPositive.lo = N3.frac (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd1ef0ba573b3193
  have hBridge12 : q11EdgeS005G013082P07AtanPositive.hi = N3.frac (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d2ec99fe73c20e0
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G013082P07AtanShifted.lo = q11EdgeS005G013082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G013082P07AtanShifted.hi = q11EdgeS005G013082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G013082P07AtanValue_exact : atanI q11EdgeS005G013082P07AtanArgument = q11EdgeS005G013082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082P07AtanArgument q11EdgeS005G013082P07AtanMagnitude q11EdgeS005G013082P07AtanPositive q11EdgeS005G013082P07AtanValue
    q11EdgeS005G013082P07AtanMagnitude_exact q11EdgeS005G013082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P07AtanArgument = N3.frac (-8998406045764134493) (29392568103906250000) := by simp only [q11EdgeS005G013082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (29392568103906250000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-8998406045764134493 : Int) * 1 < (0 : Int) * 29392568103906250000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P07AtanPositive.lo = N3.frac (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd1ef0ba573b3193
  have hBridge10 : q11EdgeS005G013082P07AtanPositive.hi = N3.frac (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d2ec99fe73c20e0
  have hBridge11 : (-q11EdgeS005G013082P07AtanPositive.hi) = N3.frac (-4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-326648851485 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2400640117589483286998877993550825523347351376496820930746290741097317028777009547633836916867571292246636259303902131255637677696723006824624367693134424072393453416210235392 rfl
  have hInt14 : (-4380520652520101381111408080434543662525686353314742367126863286967969383012634159319350310381007435326505101856724123828744042743341781620513015730236524318486036187030191783 : Int) * 1099511627776 < ((-326648851485 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12344347875678687766475534995809094857812512719904164413481195226491717657127846984837853214014463983639532809348692208605381454414217746184093984833209767927606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G013082P07AtanPositive.hi)) = N3.frac (-326648851485) 1099511627776 := root129_rdn_cert (-326648851485 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G013082P07AtanPositive.lo) = N3.frac (-4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-326648851483 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2400692832249035736961115000592071453562551325484180465968090191443775952799684194421570282140966963620051088301868281169987151267977820845125536149590066683924862352937189375 rfl
  have hInt19 : (-4380520652506690844710121668884810778587926549729078732791404490919118451048794935265389220878690041421986497546091265962112803576582586438053103366399077125537943048872034649 : Int) * 1099511627776 ≤ (-326648851483 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12344295161019135316513297988767848927597312770916804878259395776145258733105172338050119848741068312266117980350726058691031980842962932163592816376754125316075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G013082P07AtanPositive.lo)) = N3.frac (-326648851483) 1099511627776 := root129_rup_cert (-326648851483 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G013082P07AtanValue.lo = N3.frac (-326648851485) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G013082P07AtanValue.hi = N3.frac (-326648851483) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-326648851485 : Int) * 1099511627776 = (-326648851485 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G013082P07AtanPositive.hi)) = q11EdgeS005G013082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-326648851483 : Int) * 1099511627776 = (-326648851483 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G013082P07AtanPositive.lo)) = q11EdgeS005G013082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G013082P07 : EV := ⟨⟨((-21118966523 : Rat) / 549755813888), ((-42237933035 : Rat) / 1099511627776)⟩, ⟨((315126727071 : Rat) / 2199023255552), ((315126727117 : Rat) / 2199023255552)⟩, ⟨((-326648851485 : Rat) / 1099511627776), ((-326648851483 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G013082P07AtU_exact : edge q11EdgeS005G013082P07U q11EdgeS005G013082Y = q11EdgeS005G013082P07 := by
  refine q11Edge082_exact q11EdgeS005G013082P07U q11EdgeS005G013082Y q11EdgeS005G013082P07LogArgument q11EdgeS005G013082P07AtanArgument q11EdgeS005G013082P07LogValue q11EdgeS005G013082P07AtanValue q11EdgeS005G013082P07
    q11EdgeS005G013082P07LogArgument_exact q11EdgeS005G013082P07AtanArgument_exact q11EdgeS005G013082P07LogValue_exact q11EdgeS005G013082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P07U = N3.frac (-8998406045764134493) (26635196769733480625) := by simp only [q11EdgeS005G013082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (26635196769733480625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-8998406045764134493 : Int) * 1 < (0 : Int) * 26635196769733480625 := by decide +kernel
  have hBridge19 : q11EdgeS005G013082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082P07LogValue.lo = N3.frac (315126727071) (1099511627776) := by simp only [q11EdgeS005G013082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082P07LogValue.hi = N3.frac (315126727117) (1099511627776) := by simp only [q11EdgeS005G013082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (315126727071 : Int) * (2199023255552 : Int) = (315126727071 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.lo) = N3.frac (315126727071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (315126727117 : Int) * (2199023255552 : Int) = (315126727117 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.hi) = N3.frac (315126727117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082P07AtanValue.lo = N3.frac (-326648851485) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082P07AtanValue.hi = N3.frac (-326648851483) (1099511627776) := by simp only [q11EdgeS005G013082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((315126727117 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1883896528435 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1883896528435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (26635196769733480625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (11714283422569486532671963136000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-8998406045764134493 : Int) * (-1883896528435 : Int) * (11714283422569486532671963136000 : Int) = (3390413182212713741639027761691 : Int) * 26635196769733480625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.hi) - (1 : Rat))) = N3.frac (3390413182212713741639027761691) (11714283422569486532671963136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (-326648851485 : Int) * (2928570855642371633167990784 : Int) = (-960104861333562070461328125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082P07AtanValue.lo) = N3.frac (-960104861333562070461328125) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11714283422569486532671963136000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (11714283422569486532671963136000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3390413182212713741639027761691 : Int) * 2928570855642371633167990784 + (-960104861333562070461328125 : Int) * 11714283422569486532671963136000) * (11714283422569486532671963136000 : Int) = (-450006263121534540206284738309 : Int) * 11714283422569486532671963136000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P07AtanValue.lo)) = N3.frac (-450006263121534540206284738309) (11714283422569486532671963136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((315126727071 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1883896528481 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1883896528481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (26635196769733480625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (58571417112847432663359815680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-8998406045764134493 : Int) * (-1883896528481 : Int) * (58571417112847432663359815680000 : Int) = (16952065911477495386300288995133 : Int) * 26635196769733480625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.lo) - (1 : Rat))) = N3.frac (16952065911477495386300288995133) (58571417112847432663359815680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (-326648851483 : Int) * (2928570855642371633167990784 : Int) = (-960104861327683556840546875 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082P07AtanValue.hi) = N3.frac (-960104861327683556840546875) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (58571417112847432663359815680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (58571417112847432663359815680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((16952065911477495386300288995133 : Int) * 2928570855642371633167990784 + (-960104861327683556840546875 : Int) * 58571417112847432663359815680000) * (58571417112847432663359815680000 : Int) = (-2250031315076175750510648504867 : Int) * 58571417112847432663359815680000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P07AtanValue.hi)) = N3.frac (-2250031315076175750510648504867) (58571417112847432663359815680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11714283422569486532671963136000 : Nat) := by decide +kernel
  have hInt79 : (-42237933046 : Int) * 11714283422569486532671963136000 ≤ (-450006263121534540206284738309 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-450006263121534540206284738309 : Int) * 1099511627776 < ((-42237933046 : Int)+1) * 11714283422569486532671963136000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P07AtanValue.lo))) = N3.frac (-42237933046) 1099511627776 := root129_rdn_cert (-42237933046 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (58571417112847432663359815680000 : Nat) := by decide +kernel
  have hInt83 : ((-42237933035 : Int)-1) * 58571417112847432663359815680000 < (-2250031315076175750510648504867 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2250031315076175750510648504867 : Int) * 1099511627776 ≤ (-42237933035 : Int) * 58571417112847432663359815680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P07AtanValue.hi))) = N3.frac (-42237933035) 1099511627776 := root129_rup_cert (-42237933035 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082P07.g.lo = N3.frac (-21118966523) (549755813888) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-42237933046 : Int) * 549755813888 = (-21118966523 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P07AtanValue.lo))) = q11EdgeS005G013082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082P07.g.hi = N3.frac (-42237933035) (1099511627776) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-42237933035 : Int) * 1099511627776 = (-42237933035 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P07AtanValue.hi))) = q11EdgeS005G013082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082P07.l.lo = N3.frac (315126727071) (2199023255552) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (315126727071 : Int) * 2199023255552 = (315126727071 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.lo) = q11EdgeS005G013082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082P07.l.hi = N3.frac (315126727117) (2199023255552) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (315126727117 : Int) * 2199023255552 = (315126727117 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P07LogValue.hi) = q11EdgeS005G013082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082P07.a.lo = N3.frac (-326648851485) (1099511627776) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-326648851485 : Int) * 1099511627776 = (-326648851485 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082P07AtanValue.lo = q11EdgeS005G013082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082P07.a.hi = N3.frac (-326648851483) (1099511627776) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-326648851483 : Int) * 1099511627776 = (-326648851483 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082P07AtanValue.hi = q11EdgeS005G013082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082P07_exact : edge (q11EdgeS005G013082X - pinnedEdge 7) q11EdgeS005G013082Y = q11EdgeS005G013082P07 := by
  rw [q11EdgeS005G013082P07U_exact]
  exact q11EdgeS005G013082P07AtU_exact

end Li2Lean.P0.Q11Data
end
