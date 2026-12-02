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

def q11EdgeS005G013082P02U : Rat := ((61188735482554327181 : Rat) / 213081574157867845000)
def q11EdgeS005G013082P02LogArgument : Rat := ((59035137173491094021798253251107595406761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082P02AtanArgument : Rat := ((61188735482554327181 : Rat) / 235140544831250000000)
theorem q11EdgeS005G013082P02U_exact : q11EdgeS005G013082X - pinnedEdge 2 = q11EdgeS005G013082P02U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 32 - (16 : Int) * 213081574157867845000) * (213081574157867845000 : Int) = (61188735482554327181 : Int) * 213081574157867845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X - pinnedEdge 2) = N3.frac (61188735482554327181) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082P02U = N3.frac (61188735482554327181) (213081574157867845000) := by simp only [q11EdgeS005G013082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (61188735482554327181 : Int) * 213081574157867845000 = (61188735482554327181 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X - pinnedEdge 2) = q11EdgeS005G013082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082P02LogArgument_exact : q11EdgeS005G013082P02U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082P02LogArgument := by
  have hBridge1 : q11EdgeS005G013082P02U = N3.frac (61188735482554327181) (213081574157867845000) := by simp only [q11EdgeS005G013082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61188735482554327181 : Int) * (61188735482554327181 : Int) * (45403757245594933818098316484944025000000 : Int) = (3744061349954002930821690751107595406761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P02U * q11EdgeS005G013082P02U) = N3.frac (3744061349954002930821690751107595406761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02U ^ 2) = (q11EdgeS005G013082P02U * q11EdgeS005G013082P02U) := pow_two q11EdgeS005G013082P02U
  have hBridge8 : (q11EdgeS005G013082P02U ^ 2) = N3.frac (3744061349954002930821690751107595406761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3744061349954002930821690751107595406761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (59035137173491094021798253251107595406761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082P02U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (59035137173491094021798253251107595406761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082P02LogArgument = N3.frac (59035137173491094021798253251107595406761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59035137173491094021798253251107595406761 : Int) * 45403757245594933818098316484944025000000 = (59035137173491094021798253251107595406761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082P02U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082P02AtanArgument_exact : q11EdgeS005G013082P02U / q11EdgeS005G013082Y = q11EdgeS005G013082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G013082P02U = N3.frac (61188735482554327181) (213081574157867845000) := by simp only [q11EdgeS005G013082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61188735482554327181 : Int) * 42616314831573569 * (235140544831250000000 : Int) = (61188735482554327181 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P02U / q11EdgeS005G013082Y) = N3.frac (61188735482554327181) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082P02AtanArgument = N3.frac (61188735482554327181) (235140544831250000000) := by simp only [q11EdgeS005G013082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61188735482554327181 : Int) * 235140544831250000000 = (61188735482554327181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P02U / q11EdgeS005G013082Y) = q11EdgeS005G013082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082P02LogK : Int := 0
def q11EdgeS005G013082P02LogDown : Rat := ((1429613400021 : Rat) / 1099511627776)
def q11EdgeS005G013082P02LogUp : Rat := ((714806700011 : Rat) / 549755813888)
def q11EdgeS005G013082P02LogY : Rat := ((330101772245 : Rat) / 2529125027797)
theorem q11EdgeS005G013082P02LogK_exact : logRed q11EdgeS005G013082P02LogArgument = q11EdgeS005G013082P02LogK := by
  have hBridge1 : q11EdgeS005G013082P02LogArgument = N3.frac (59035137173491094021798253251107595406761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-10075185346358128179110989449657978325159 : Int) * 59035137173491094021798253251107595406761 + (13100016057113993887477268263857274209765 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082P02LogArgument.num = (59035137173491094021798253251107595406761 : Int) ∧ q11EdgeS005G013082P02LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (-10075185346358128179110989449657978325159) (13100016057113993887477268263857274209765) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 59035137173491094021798253251107595406761 := by decide +kernel
  have hInt6 : (59035137173491094021798253251107595406761 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 59035137173491094021798253251107595406761 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45403757245594933818098316484944025000000 := by decide +kernel
  have hInt9 : (45403757245594933818098316484944025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 45403757245594933818098316484944025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59035137173491094021798253251107595406761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (59035137173491094021798253251107595406761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P02LogArgument / pow2z (0 : Int)) = N3.frac (59035137173491094021798253251107595406761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (59035137173491094021798253251107595406761 : Int) * 3 ≤ (4 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G013082P02LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 45403757245594933818098316484944025000000 ≤ (59035137173491094021798253251107595406761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G013082P02LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 59035137173491094021798253251107595406761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G013082P02LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G013082P02LogDown_exact : rdn (q11EdgeS005G013082P02LogArgument / pow2z q11EdgeS005G013082P02LogK) = q11EdgeS005G013082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P02LogArgument = N3.frac (59035137173491094021798253251107595406761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (59035137173491094021798253251107595406761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (59035137173491094021798253251107595406761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P02LogArgument / pow2z q11EdgeS005G013082P02LogK) = N3.frac (59035137173491094021798253251107595406761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45403757245594933818098316484944025000000 : Nat) := by decide +kernel
  have hInt17 : (1429613400021 : Int) * 45403757245594933818098316484944025000000 ≤ (59035137173491094021798253251107595406761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (59035137173491094021798253251107595406761 : Int) * 1099511627776 < ((1429613400021 : Int)+1) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082P02LogArgument / pow2z q11EdgeS005G013082P02LogK)) = N3.frac (1429613400021) 1099511627776 := root129_rdn_cert (1429613400021 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P02LogDown = N3.frac (1429613400021) (1099511627776) := by simp only [q11EdgeS005G013082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1429613400021 : Int) * 1099511627776 = (1429613400021 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082P02LogArgument / pow2z q11EdgeS005G013082P02LogK)) = q11EdgeS005G013082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P02LogUp_exact : rup (q11EdgeS005G013082P02LogArgument / pow2z q11EdgeS005G013082P02LogK) = q11EdgeS005G013082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P02LogArgument = N3.frac (59035137173491094021798253251107595406761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (59035137173491094021798253251107595406761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (59035137173491094021798253251107595406761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P02LogArgument / pow2z q11EdgeS005G013082P02LogK) = N3.frac (59035137173491094021798253251107595406761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45403757245594933818098316484944025000000 : Nat) := by decide +kernel
  have hInt17 : ((1429613400022 : Int)-1) * 45403757245594933818098316484944025000000 < (59035137173491094021798253251107595406761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (59035137173491094021798253251107595406761 : Int) * 1099511627776 ≤ (1429613400022 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082P02LogArgument / pow2z q11EdgeS005G013082P02LogK)) = N3.frac (1429613400022) 1099511627776 := root129_rup_cert (1429613400022 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P02LogUp = N3.frac (714806700011) (549755813888) := by simp only [q11EdgeS005G013082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1429613400022 : Int) * 549755813888 = (714806700011 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082P02LogArgument / pow2z q11EdgeS005G013082P02LogK)) = q11EdgeS005G013082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P02LogY_exact : logCoordinate q11EdgeS005G013082P02LogDown = q11EdgeS005G013082P02LogY := by
  have hBridge1 : q11EdgeS005G013082P02LogDown = N3.frac (1429613400021) (1099511627776) := by simp only [q11EdgeS005G013082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1429613400021 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (330101772245 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082P02LogDown - (1 : Rat)) = N3.frac (330101772245) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1429613400021 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2529125027797 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P02LogDown + (1 : Rat)) = N3.frac (2529125027797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (330101772245 : Int) * 1099511627776 * (2529125027797 : Int) = (330101772245 : Int) * 1099511627776 * (2529125027797 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082P02LogDown - (1 : Rat)) / (q11EdgeS005G013082P02LogDown + (1 : Rat))) = N3.frac (330101772245) (2529125027797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082P02LogDown = ((q11EdgeS005G013082P02LogDown - (1 : Rat)) / (q11EdgeS005G013082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082P02LogDown = N3.frac (330101772245) (2529125027797) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (330101772245 : Int) * 2529125027797 = (330101772245 : Int) * 2529125027797 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082P02LogDown = q11EdgeS005G013082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082P02LogH0 : Rat := ((1066160842282917283816467074042954902046545999603114224809714993138778663988231664914064042301475386082364718173054444446204676 : Rat) / 1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851)
def q11EdgeS005G013082P02LogH1 : Rat := ((55814500395706155116905254636790057439605957394031895000180780507488416297111499581854173235822962593 : Rat) / 165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339)
def q11EdgeS005G013082P02LogH2 : Rat := ((26228884745540093823241403817797624143971566167099060230942815958985847041696 : Rat) / 129546890996174671455633382812206685869279168396834770212946788935981883822855)
def q11EdgeS005G013082P02LogH3 : Rat := ((4104989820475659745042716098613174206778104393997119 : Rat) / 28354006321361774710754737177503517309510187605872933)
def q11EdgeS005G013082P02LogH4 : Rat := ((71341912088874544920465524 : Rat) / 633250867216688426244647691)
def q11EdgeS005G013082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P02LogP1 : Rat := ((108967180039289852340025 : Rat) / 6396473406229176022673209)
def q11EdgeS005G013082P02LogP2 : Rat := ((11873846325715008825761543255900967968217000625 : Rat) / 40914872036597077504696590443728019205642406357681)
def q11EdgeS005G013082P02LogP3 : Rat := ((1293859550333047664263837808887657536562452089880200791833143137515625 : Rat) / 261710890901362972637643197600417547210664986660272263056458159466630068329)
def q11EdgeS005G013082P02LogP4 : Rat := ((140988226566695815461733769051733387069469098324601103357956196934352138998369049271250390625 : Rat) / 1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761)
def q11EdgeS005G013082P02LogP5 : Rat := ((15363089467713331532152995181190237402629321684808306387848272811254289882942905018101644390473259181055351572265625 : Rat) / 10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049)
def q11EdgeS005G013082P02LogP6 : Rat := ((1674072535988036302136841284032339189541041567184790920345356668339209848184732407343049122651622126207047281790327287308129629297119140625 : Rat) / 68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241)
theorem q11EdgeS005G013082P02LogH6_exact : hsum (q11EdgeS005G013082P02LogY ^ 2) 6 0 = q11EdgeS005G013082P02LogH6 := by
  have hBridge1 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge8 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082P02LogH5_exact : hsum (q11EdgeS005G013082P02LogY ^ 2) 5 1 = q11EdgeS005G013082P02LogH5 := by
  have hBridge1 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge8 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (108967180039289852340025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6396473406229176022673209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH6)) = q11EdgeS005G013082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 5 0 q11EdgeS005G013082P02LogH6 q11EdgeS005G013082P02LogH5 q11EdgeS005G013082P02LogH6_exact hBridge32
theorem q11EdgeS005G013082P02LogH4_exact : hsum (q11EdgeS005G013082P02LogY ^ 2) 4 2 = q11EdgeS005G013082P02LogH4 := by
  have hBridge1 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge8 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P02LogH4 = N3.frac (71341912088874544920465524) (633250867216688426244647691) := by simp only [q11EdgeS005G013082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70361207468520936249405299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (108967180039289852340025 : Int) * (1 : Int) * (70361207468520936249405299 : Int) = (108967180039289852340025 : Int) * 6396473406229176022673209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH5) = N3.frac (108967180039289852340025) (70361207468520936249405299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70361207468520936249405299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (633250867216688426244647691 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70361207468520936249405299 + (108967180039289852340025 : Int) * 9) * (633250867216688426244647691 : Int) = (71341912088874544920465524 : Int) * 9 * 70361207468520936249405299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH5)) = N3.frac (71341912088874544920465524) (633250867216688426244647691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (633250867216688426244647691 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (633250867216688426244647691 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71341912088874544920465524 : Int) * 633250867216688426244647691 = (71341912088874544920465524 : Int) * 633250867216688426244647691 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH5)) = q11EdgeS005G013082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 4 1 q11EdgeS005G013082P02LogH5 q11EdgeS005G013082P02LogH4 q11EdgeS005G013082P02LogH5_exact hBridge32
theorem q11EdgeS005G013082P02LogH3_exact : hsum (q11EdgeS005G013082P02LogY ^ 2) 3 3 = q11EdgeS005G013082P02LogH3 := by
  have hBridge1 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge8 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P02LogH3 = N3.frac (4104989820475659745042716098613174206778104393997119) (28354006321361774710754737177503517309510187605872933) := by simp only [q11EdgeS005G013082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P02LogH4 = N3.frac (71341912088874544920465524) (633250867216688426244647691) := by simp only [q11EdgeS005G013082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (633250867216688426244647691 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4050572331623110672964962453929073901358598229410419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (108967180039289852340025 : Int) * (71341912088874544920465524 : Int) * (4050572331623110672964962453929073901358598229410419 : Int) = (7773926978935581725393377812014329345643737798100 : Int) * 6396473406229176022673209 * 633250867216688426244647691 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH4) = N3.frac (7773926978935581725393377812014329345643737798100) (4050572331623110672964962453929073901358598229410419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4050572331623110672964962453929073901358598229410419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28354006321361774710754737177503517309510187605872933 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4050572331623110672964962453929073901358598229410419 + (7773926978935581725393377812014329345643737798100 : Int) * 7) * (28354006321361774710754737177503517309510187605872933 : Int) = (4104989820475659745042716098613174206778104393997119 : Int) * 7 * 4050572331623110672964962453929073901358598229410419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH4)) = N3.frac (4104989820475659745042716098613174206778104393997119) (28354006321361774710754737177503517309510187605872933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28354006321361774710754737177503517309510187605872933 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28354006321361774710754737177503517309510187605872933 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4104989820475659745042716098613174206778104393997119 : Int) * 28354006321361774710754737177503517309510187605872933 = (4104989820475659745042716098613174206778104393997119 : Int) * 28354006321361774710754737177503517309510187605872933 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH4)) = q11EdgeS005G013082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 3 2 q11EdgeS005G013082P02LogH4 q11EdgeS005G013082P02LogH3 q11EdgeS005G013082P02LogH4_exact hBridge32
theorem q11EdgeS005G013082P02LogH2_exact : hsum (q11EdgeS005G013082P02LogY ^ 2) 2 4 = q11EdgeS005G013082P02LogH2 := by
  have hBridge1 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge8 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P02LogH2 = N3.frac (26228884745540093823241403817797624143971566167099060230942815958985847041696) (129546890996174671455633382812206685869279168396834770212946788935981883822855) := by simp only [q11EdgeS005G013082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P02LogH3 = N3.frac (4104989820475659745042716098613174206778104393997119) (28354006321361774710754737177503517309510187605872933) := by simp only [q11EdgeS005G013082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28354006321361774710754737177503517309510187605872933 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25909378199234934291126676562441337173855833679366954042589357787196376764571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (108967180039289852340025 : Int) * (4104989820475659745042716098613174206778104393997119 : Int) * (25909378199234934291126676562441337173855833679366954042589357787196376764571 : Int) = (63901309261031906422945451071257394023146497546421237670691634357894055425 : Int) * 6396473406229176022673209 * 28354006321361774710754737177503517309510187605872933 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH3) = N3.frac (63901309261031906422945451071257394023146497546421237670691634357894055425) (25909378199234934291126676562441337173855833679366954042589357787196376764571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25909378199234934291126676562441337173855833679366954042589357787196376764571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (129546890996174671455633382812206685869279168396834770212946788935981883822855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 25909378199234934291126676562441337173855833679366954042589357787196376764571 + (63901309261031906422945451071257394023146497546421237670691634357894055425 : Int) * 5) * (129546890996174671455633382812206685869279168396834770212946788935981883822855 : Int) = (26228884745540093823241403817797624143971566167099060230942815958985847041696 : Int) * 5 * 25909378199234934291126676562441337173855833679366954042589357787196376764571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH3)) = N3.frac (26228884745540093823241403817797624143971566167099060230942815958985847041696) (129546890996174671455633382812206685869279168396834770212946788935981883822855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129546890996174671455633382812206685869279168396834770212946788935981883822855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (129546890996174671455633382812206685869279168396834770212946788935981883822855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26228884745540093823241403817797624143971566167099060230942815958985847041696 : Int) * 129546890996174671455633382812206685869279168396834770212946788935981883822855 = (26228884745540093823241403817797624143971566167099060230942815958985847041696 : Int) * 129546890996174671455633382812206685869279168396834770212946788935981883822855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH3)) = q11EdgeS005G013082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 2 3 q11EdgeS005G013082P02LogH3 q11EdgeS005G013082P02LogH2 q11EdgeS005G013082P02LogH3_exact hBridge32
theorem q11EdgeS005G013082P02LogH1_exact : hsum (q11EdgeS005G013082P02LogY ^ 2) 1 5 = q11EdgeS005G013082P02LogH1 := by
  have hBridge1 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge8 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P02LogH1 = N3.frac (55814500395706155116905254636790057439605957394031895000180780507488416297111499581854173235822962593) (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339) := by simp only [q11EdgeS005G013082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P02LogH2 = N3.frac (26228884745540093823241403817797624143971566167099060230942815958985847041696) (129546890996174671455633382812206685869279168396834770212946788935981883822855) := by simp only [q11EdgeS005G013082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129546890996174671455633382812206685869279168396834770212946788935981883822855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (108967180039289852340025 : Int) * (26228884745540093823241403817797624143971566167099060230942815958985847041696 : Int) * (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 : Int) = (571617521259410121909967743050036046437931503425420010096689705618074085312615706819407261868936480 : Int) * 6396473406229176022673209 * 129546890996174671455633382812206685869279168396834770212946788935981883822855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH2) = N3.frac (571617521259410121909967743050036046437931503425420010096689705618074085312615706819407261868936480) (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 + (571617521259410121909967743050036046437931503425420010096689705618074085312615706819407261868936480 : Int) * 3) * (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 : Int) = (55814500395706155116905254636790057439605957394031895000180780507488416297111499581854173235822962593 : Int) * 3 * 165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH2)) = N3.frac (55814500395706155116905254636790057439605957394031895000180780507488416297111499581854173235822962593) (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55814500395706155116905254636790057439605957394031895000180780507488416297111499581854173235822962593 : Int) * 165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 = (55814500395706155116905254636790057439605957394031895000180780507488416297111499581854173235822962593 : Int) * 165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH2)) = q11EdgeS005G013082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 1 4 q11EdgeS005G013082P02LogH2 q11EdgeS005G013082P02LogH1 q11EdgeS005G013082P02LogH2_exact hBridge32
theorem q11EdgeS005G013082P02LogH0_exact : hsum (q11EdgeS005G013082P02LogY ^ 2) 0 6 = q11EdgeS005G013082P02LogH0 := by
  have hBridge1 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge8 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P02LogH0 = N3.frac (1066160842282917283816467074042954902046545999603114224809714993138778663988231664914064042301475386082364718173054444446204676) (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851) := by simp only [q11EdgeS005G013082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P02LogH1 = N3.frac (55814500395706155116905254636790057439605957394031895000180780507488416297111499581854173235822962593) (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339) := by simp only [q11EdgeS005G013082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (108967180039289852340025 : Int) * (55814500395706155116905254636790057439605957394031895000180780507488416297111499581854173235822962593 : Int) * (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 : Int) = (6081948713421927310711297692035172357559385808175960713457633642842319543382456915092476026233553210342508292991209091684825 : Int) * 6396473406229176022673209 * 165728648623340234984985860681220064179504077671819424970252272405611026635396651625104297921862078339 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH1) = N3.frac (6081948713421927310711297692035172357559385808175960713457633642842319543382456915092476026233553210342508292991209091684825) (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 + (6081948713421927310711297692035172357559385808175960713457633642842319543382456915092476026233553210342508292991209091684825 : Int) * 1) * (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 : Int) = (1066160842282917283816467074042954902046545999603114224809714993138778663988231664914064042301475386082364718173054444446204676 : Int) * 1 * 1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH1)) = N3.frac (1066160842282917283816467074042954902046545999603114224809714993138778663988231664914064042301475386082364718173054444446204676) (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1066160842282917283816467074042954902046545999603114224809714993138778663988231664914064042301475386082364718173054444446204676 : Int) * 1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 = (1066160842282917283816467074042954902046545999603114224809714993138778663988231664914064042301475386082364718173054444446204676 : Int) * 1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P02LogY ^ 2) * q11EdgeS005G013082P02LogH1)) = q11EdgeS005G013082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 0 5 q11EdgeS005G013082P02LogH1 q11EdgeS005G013082P02LogH0 q11EdgeS005G013082P02LogH1_exact hBridge32
theorem q11EdgeS005G013082P02LogP0_exact : (q11EdgeS005G013082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P02LogP0 := by
  have hBridge1 : q11EdgeS005G013082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082P02LogP1_exact : (q11EdgeS005G013082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P02LogP1 := by
  have hBridge1 : q11EdgeS005G013082P02LogP1 = N3.frac (108967180039289852340025) (6396473406229176022673209) := by simp only [q11EdgeS005G013082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge10 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (108967180039289852340025 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 1 * 6396473406229176022673209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P02LogP0 * (q11EdgeS005G013082P02LogY ^ 2)) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (108967180039289852340025 : Int) * 6396473406229176022673209 = (108967180039289852340025 : Int) * 6396473406229176022673209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P02LogP0 * (q11EdgeS005G013082P02LogY ^ 2)) = q11EdgeS005G013082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 0 q11EdgeS005G013082P02LogP0 q11EdgeS005G013082P02LogP1 q11EdgeS005G013082P02LogP0_exact hBridge19
theorem q11EdgeS005G013082P02LogP2_exact : (q11EdgeS005G013082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P02LogP2 := by
  have hBridge1 : q11EdgeS005G013082P02LogP2 = N3.frac (11873846325715008825761543255900967968217000625) (40914872036597077504696590443728019205642406357681) := by simp only [q11EdgeS005G013082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P02LogP1 = N3.frac (108967180039289852340025) (6396473406229176022673209) := by simp only [q11EdgeS005G013082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge10 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge9.trans hBridge8
  have hInt11 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40914872036597077504696590443728019205642406357681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (108967180039289852340025 : Int) * (108967180039289852340025 : Int) * (40914872036597077504696590443728019205642406357681 : Int) = (11873846325715008825761543255900967968217000625 : Int) * 6396473406229176022673209 * 6396473406229176022673209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P02LogP1 * (q11EdgeS005G013082P02LogY ^ 2)) = N3.frac (11873846325715008825761543255900967968217000625) (40914872036597077504696590443728019205642406357681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40914872036597077504696590443728019205642406357681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40914872036597077504696590443728019205642406357681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11873846325715008825761543255900967968217000625 : Int) * 40914872036597077504696590443728019205642406357681 = (11873846325715008825761543255900967968217000625 : Int) * 40914872036597077504696590443728019205642406357681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P02LogP1 * (q11EdgeS005G013082P02LogY ^ 2)) = q11EdgeS005G013082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 1 q11EdgeS005G013082P02LogP1 q11EdgeS005G013082P02LogP2 q11EdgeS005G013082P02LogP1_exact hBridge19
theorem q11EdgeS005G013082P02LogP3_exact : (q11EdgeS005G013082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P02LogP3 := by
  have hBridge1 : q11EdgeS005G013082P02LogP3 = N3.frac (1293859550333047664263837808887657536562452089880200791833143137515625) (261710890901362972637643197600417547210664986660272263056458159466630068329) := by simp only [q11EdgeS005G013082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P02LogP2 = N3.frac (11873846325715008825761543255900967968217000625) (40914872036597077504696590443728019205642406357681) := by simp only [q11EdgeS005G013082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge10 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge9.trans hBridge8
  have hInt11 : (40914872036597077504696590443728019205642406357681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (261710890901362972637643197600417547210664986660272263056458159466630068329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11873846325715008825761543255900967968217000625 : Int) * (108967180039289852340025 : Int) * (261710890901362972637643197600417547210664986660272263056458159466630068329 : Int) = (1293859550333047664263837808887657536562452089880200791833143137515625 : Int) * 40914872036597077504696590443728019205642406357681 * 6396473406229176022673209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P02LogP2 * (q11EdgeS005G013082P02LogY ^ 2)) = N3.frac (1293859550333047664263837808887657536562452089880200791833143137515625) (261710890901362972637643197600417547210664986660272263056458159466630068329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (261710890901362972637643197600417547210664986660272263056458159466630068329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (261710890901362972637643197600417547210664986660272263056458159466630068329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1293859550333047664263837808887657536562452089880200791833143137515625 : Int) * 261710890901362972637643197600417547210664986660272263056458159466630068329 = (1293859550333047664263837808887657536562452089880200791833143137515625 : Int) * 261710890901362972637643197600417547210664986660272263056458159466630068329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P02LogP2 * (q11EdgeS005G013082P02LogY ^ 2)) = q11EdgeS005G013082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 2 q11EdgeS005G013082P02LogP2 q11EdgeS005G013082P02LogP3 q11EdgeS005G013082P02LogP2_exact hBridge19
theorem q11EdgeS005G013082P02LogP4_exact : (q11EdgeS005G013082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P02LogP4 := by
  have hBridge1 : q11EdgeS005G013082P02LogP4 = N3.frac (140988226566695815461733769051733387069469098324601103357956196934352138998369049271250390625) (1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761) := by simp only [q11EdgeS005G013082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P02LogP3 = N3.frac (1293859550333047664263837808887657536562452089880200791833143137515625) (261710890901362972637643197600417547210664986660272263056458159466630068329) := by simp only [q11EdgeS005G013082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge10 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge9.trans hBridge8
  have hInt11 : (261710890901362972637643197600417547210664986660272263056458159466630068329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1293859550333047664263837808887657536562452089880200791833143137515625 : Int) * (108967180039289852340025 : Int) * (1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761 : Int) = (140988226566695815461733769051733387069469098324601103357956196934352138998369049271250390625 : Int) * 261710890901362972637643197600417547210664986660272263056458159466630068329 * 6396473406229176022673209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P02LogP3 * (q11EdgeS005G013082P02LogY ^ 2)) = N3.frac (140988226566695815461733769051733387069469098324601103357956196934352138998369049271250390625) (1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (140988226566695815461733769051733387069469098324601103357956196934352138998369049271250390625 : Int) * 1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761 = (140988226566695815461733769051733387069469098324601103357956196934352138998369049271250390625 : Int) * 1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P02LogP3 * (q11EdgeS005G013082P02LogY ^ 2)) = q11EdgeS005G013082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 3 q11EdgeS005G013082P02LogP3 q11EdgeS005G013082P02LogP4 q11EdgeS005G013082P02LogP3_exact hBridge19
theorem q11EdgeS005G013082P02LogP5_exact : (q11EdgeS005G013082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P02LogP5 := by
  have hBridge1 : q11EdgeS005G013082P02LogP5 = N3.frac (15363089467713331532152995181190237402629321684808306387848272811254289882942905018101644390473259181055351572265625) (10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049) := by simp only [q11EdgeS005G013082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P02LogP4 = N3.frac (140988226566695815461733769051733387069469098324601103357956196934352138998369049271250390625) (1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761) := by simp only [q11EdgeS005G013082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge10 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge9.trans hBridge8
  have hInt11 : (1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (140988226566695815461733769051733387069469098324601103357956196934352138998369049271250390625 : Int) * (108967180039289852340025 : Int) * (10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049 : Int) = (15363089467713331532152995181190237402629321684808306387848272811254289882942905018101644390473259181055351572265625 : Int) * 1674026753771113484696826875567879436156606845169893181517699721268798248842390420455598968907697761 * 6396473406229176022673209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P02LogP4 * (q11EdgeS005G013082P02LogY ^ 2)) = N3.frac (15363089467713331532152995181190237402629321684808306387848272811254289882942905018101644390473259181055351572265625) (10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15363089467713331532152995181190237402629321684808306387848272811254289882942905018101644390473259181055351572265625 : Int) * 10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049 = (15363089467713331532152995181190237402629321684808306387848272811254289882942905018101644390473259181055351572265625 : Int) * 10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P02LogP4 * (q11EdgeS005G013082P02LogY ^ 2)) = q11EdgeS005G013082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 4 q11EdgeS005G013082P02LogP4 q11EdgeS005G013082P02LogP5 q11EdgeS005G013082P02LogP4_exact hBridge19
theorem q11EdgeS005G013082P02LogP6_exact : (q11EdgeS005G013082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P02LogP6 := by
  have hBridge1 : q11EdgeS005G013082P02LogP6 = N3.frac (1674072535988036302136841284032339189541041567184790920345356668339209848184732407343049122651622126207047281790327287308129629297119140625) (68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241) := by simp only [q11EdgeS005G013082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P02LogP5 = N3.frac (15363089467713331532152995181190237402629321684808306387848272811254289882942905018101644390473259181055351572265625) (10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049) := by simp only [q11EdgeS005G013082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge10 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge9.trans hBridge8
  have hInt11 : (10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15363089467713331532152995181190237402629321684808306387848272811254289882942905018101644390473259181055351572265625 : Int) * (108967180039289852340025 : Int) * (68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241 : Int) = (1674072535988036302136841284032339189541041567184790920345356668339209848184732407343049122651622126207047281790327287308129629297119140625 : Int) * 10707867611813084409149048245968886158474612260554931960568256156524609539846961696959308750254968008808305150303669043985049 * 6396473406229176022673209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P02LogP5 * (q11EdgeS005G013082P02LogY ^ 2)) = N3.frac (1674072535988036302136841284032339189541041567184790920345356668339209848184732407343049122651622126207047281790327287308129629297119140625) (68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1674072535988036302136841284032339189541041567184790920345356668339209848184732407343049122651622126207047281790327287308129629297119140625 : Int) * 68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241 = (1674072535988036302136841284032339189541041567184790920345356668339209848184732407343049122651622126207047281790327287308129629297119140625 : Int) * 68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P02LogP5 * (q11EdgeS005G013082P02LogY ^ 2)) = q11EdgeS005G013082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02LogY ^ 2) 5 q11EdgeS005G013082P02LogP5 q11EdgeS005G013082P02LogP6 q11EdgeS005G013082P02LogP5_exact hBridge19
def q11EdgeS005G013082P02LogPositive : QI := ⟨((144331765263 : Rat) / 549755813888), ((144331765271 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082P02LogPositive_exact : logPos q11EdgeS005G013082P02LogArgument q11EdgeS005G013082P02LogK = q11EdgeS005G013082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082P02LogArgument q11EdgeS005G013082P02LogK q11EdgeS005G013082P02LogDown q11EdgeS005G013082P02LogUp q11EdgeS005G013082P02LogY q11EdgeS005G013082P02LogH0 q11EdgeS005G013082P02LogP6 q11EdgeS005G013082P02LogPositive
    q11EdgeS005G013082P02LogDown_exact q11EdgeS005G013082P02LogUp_exact q11EdgeS005G013082P02LogY_exact q11EdgeS005G013082P02LogH0_exact q11EdgeS005G013082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P02LogDown = N3.frac (1429613400021) (1099511627776) := by simp only [q11EdgeS005G013082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P02LogUp = N3.frac (714806700011) (549755813888) := by simp only [q11EdgeS005G013082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P02LogY = N3.frac (330101772245) (2529125027797) := by simp only [q11EdgeS005G013082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082P02LogH0 = N3.frac (1066160842282917283816467074042954902046545999603114224809714993138778663988231664914064042301475386082364718173054444446204676) (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851) := by simp only [q11EdgeS005G013082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P02LogP6 = N3.frac (1674072535988036302136841284032339189541041567184790920345356668339209848184732407343049122651622126207047281790327287308129629297119140625) (68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241) := by simp only [q11EdgeS005G013082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1429613400021 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2529125027797 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2529125027797 ≤ (330101772245 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G013082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (330101772245 : Int) * (1066160842282917283816467074042954902046545999603114224809714993138778663988231664914064042301475386082364718173054444446204676 : Int) * (2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247 : Int) = (351941583535812927076557438456269050422175211949903072230856267128458852217308632411759525989145673524034201009385230716566061111606017620 : Int) * 2529125027797 * 1060078893569495356505755776350919729688986613794938264096257359495936344444849207998971566275241832872022209880063235354519851 := by decide +kernel
  have hBridge21 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogH0) = N3.frac (351941583535812927076557438456269050422175211949903072230856267128458852217308632411759525989145673524034201009385230716566061111606017620) (2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (351941583535812927076557438456269050422175211949903072230856267128458852217308632411759525989145673524034201009385230716566061111606017620 : Int) * (2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247 : Int) = (703883167071625854153114876912538100844350423899806144461712534256917704434617264823519051978291347048068402018770461433132122223212035240 : Int) * 1 * 2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogH0)) = N3.frac (703883167071625854153114876912538100844350423899806144461712534256917704434617264823519051978291347048068402018770461433132122223212035240) (2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (173226324640728533143578010753766245383016053621175811678409591081512420296051261756361510439303361432844987947117992136937591628520244973131253430768243590743077 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (330101772245 : Int) * (1674072535988036302136841284032339189541041567184790920345356668339209848184732407343049122651622126207047281790327287308129629297119140625 : Int) * (173226324640728533143578010753766245383016053621175811678409591081512420296051261756361510439303361432844987947117992136937591628520244973131253430768243590743077 : Int) = (552614310996332325452767588365356586360464789490911718215786863675401851708737563815025767069392837585001367527496954038996886027173901993223876953125 : Int) * 2529125027797 * 68492590416385112376541705935071001040220407336991706195641233217525057301836502322824002519355335700024601984296596957226347455542713290727208852241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) = N3.frac (552614310996332325452767588365356586360464789490911718215786863675401851708737563815025767069392837585001367527496954038996886027173901993223876953125) (173226324640728533143578010753766245383016053621175811678409591081512420296051261756361510439303361432844987947117992136937591628520244973131253430768243590743077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2529125027797 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (330101772245 : Int) * (330101772245 : Int) * (6396473406229176022673209 : Int) = (108967180039289852340025 : Int) * 2529125027797 * 2529125027797 := by decide +kernel
  have hBridge36 : (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) = N3.frac (108967180039289852340025) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G013082P02LogY ^ 2) = (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogY) := pow_two q11EdgeS005G013082P02LogY
  have hBridge38 : (q11EdgeS005G013082P02LogY ^ 2) = N3.frac (108967180039289852340025) (6396473406229176022673209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6396473406229176022673209 - (108967180039289852340025 : Int) * 1) * (6396473406229176022673209 : Int) = (6287506226189886170333184 : Int) * 1 * 6396473406229176022673209 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2)) = N3.frac (6287506226189886170333184) (6396473406229176022673209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (173226324640728533143578010753766245383016053621175811678409591081512420296051261756361510439303361432844987947117992136937591628520244973131253430768243590743077 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6396473406229176022673209 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (170275326034795387488706551029046817181976566263847372468714541991428859968327736947615246337827352495442638870822360956209608360987624856828357645281104601546752 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6287506226189886170333184 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (552614310996332325452767588365356586360464789490911718215786863675401851708737563815025767069392837585001367527496954038996886027173901993223876953125 : Int) * 6396473406229176022673209 * (170275326034795387488706551029046817181976566263847372468714541991428859968327736947615246337827352495442638870822360956209608360987624856828357645281104601546752 : Int) = (552614310996332325452767588365356586360464789490911718215786863675401851708737563815025767069392837585001367527496954038996886027173901993223876953125 : Int) * 173226324640728533143578010753766245383016053621175811678409591081512420296051261756361510439303361432844987947117992136937591628520244973131253430768243590743077 * (6287506226189886170333184 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) / ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2))) = N3.frac (552614310996332325452767588365356586360464789490911718215786863675401851708737563815025767069392837585001367527496954038996886027173901993223876953125) (170275326034795387488706551029046817181976566263847372468714541991428859968327736947615246337827352495442638870822360956209608360987624856828357645281104601546752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170275326034795387488706551029046817181976566263847372468714541991428859968327736947615246337827352495442638870822360956209608360987624856828357645281104601546752 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (85137663017397693744353275514523408590988283131923686234357270995714429984163868473807623168913676247721319435411180478104804180493812428414178822640552300773376 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (552614310996332325452767588365356586360464789490911718215786863675401851708737563815025767069392837585001367527496954038996886027173901993223876953125 : Int) * (85137663017397693744353275514523408590988283131923686234357270995714429984163868473807623168913676247721319435411180478104804180493812428414178822640552300773376 : Int) = (552614310996332325452767588365356586360464789490911718215786863675401851708737563815025767069392837585001367527496954038996886027173901993223876953125 : Int) * 1 * 170275326034795387488706551029046817181976566263847372468714541991428859968327736947615246337827352495442638870822360956209608360987624856828357645281104601546752 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) / ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2)))) = N3.frac (552614310996332325452767588365356586360464789490911718215786863675401851708737563815025767069392837585001367527496954038996886027173901993223876953125) (85137663017397693744353275514523408590988283131923686234357270995714429984163868473807623168913676247721319435411180478104804180493812428414178822640552300773376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G013082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G013082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G013082P02LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G013082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((714806700011 : Int) * 1099511627776 - (1429613400021 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G013082P02LogUp - q11EdgeS005G013082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1429613400021 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1429613400021 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1429613400021 : Int) = (1 : Int) * 1099511627776 * (1429613400021 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G013082P02LogUp - q11EdgeS005G013082P02LogDown) / q11EdgeS005G013082P02LogDown) = N3.frac (1) (1429613400021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (85137663017397693744353275514523408590988283131923686234357270995714429984163868473807623168913676247721319435411180478104804180493812428414178822640552300773376 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((703883167071625854153114876912538100844350423899806144461712534256917704434617264823519051978291347048068402018770461433132122223212035240 : Int) * 85137663017397693744353275514523408590988283131923686234357270995714429984163868473807623168913676247721319435411180478104804180493812428414178822640552300773376 - (552614310996332325452767588365356586360464789490911718215786863675401851708737563815025767069392837585001367527496954038996886027173901993223876953125 : Int) * 2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247) * (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) = (737611632560614298551704617282810858360303875865672144650134526951136144400320903963462524862551106165344175995748918881249152958034906178554213854298163652114235 : Int) * 2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247 * 85137663017397693744353275514523408590988283131923686234357270995714429984163868473807623168913676247721319435411180478104804180493812428414178822640552300773376 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) / ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2))))) = N3.frac (737611632560614298551704617282810858360303875865672144650134526951136144400320903963462524862551106165344175995748918881249152958034906178554213854298163652114235) (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G013082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((737611632560614298551704617282810858360303875865672144650134526951136144400320903963462524862551106165344175995748918881249152958034906178554213854298163652114235 : Int) * 1 + (0 : Int) * 2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408) * (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) = (737611632560614298551704617282810858360303875865672144650134526951136144400320903963462524862551106165344175995748918881249152958034906178554213854298163652114235 : Int) * 2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) / ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2))))) + ((q11EdgeS005G013082P02LogK : Rat) * L2.lo)) = N3.frac (737611632560614298551704617282810858360303875865672144650134526951136144400320903963462524862551106165344175995748918881249152958034906178554213854298163652114235) (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (85137663017397693744353275514523408590988283131923686234357270995714429984163868473807623168913676247721319435411180478104804180493812428414178822640552300773376 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((703883167071625854153114876912538100844350423899806144461712534256917704434617264823519051978291347048068402018770461433132122223212035240 : Int) * 85137663017397693744353275514523408590988283131923686234357270995714429984163868473807623168913676247721319435411180478104804180493812428414178822640552300773376 + (552614310996332325452767588365356586360464789490911718215786863675401851708737563815025767069392837585001367527496954038996886027173901993223876953125 : Int) * 2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247) * (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) = (737611632597086843077462550762693519192417410565462820756534700353378077402897426176239204074342806791924103276359009138063951924608700656347691385850939531020485 : Int) * 2681072061165962948073882002654013176576173995778884140840345821418825829052621819713872397303283628315350399906516298152117771309963298247 * 85137663017397693744353275514523408590988283131923686234357270995714429984163868473807623168913676247721319435411180478104804180493812428414178822640552300773376 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) / ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2))))) = N3.frac (737611632597086843077462550762693519192417410565462820756534700353378077402897426176239204074342806791924103276359009138063951924608700656347691385850939531020485) (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1429613400021 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((737611632597086843077462550762693519192417410565462820756534700353378077402897426176239204074342806791924103276359009138063951924608700656347691385850939531020485 : Int) * 1429613400021 + (1 : Int) * 2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408) * (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) = (737611632599052089681567446334375664368850387085406968479572729056487597319326074838340724693645563489342295792971557326629969453415839824077474757785857355892933 : Int) * 2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 * 1429613400021 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) / ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2))))) + ((q11EdgeS005G013082P02LogUp - q11EdgeS005G013082P02LogDown) / q11EdgeS005G013082P02LogDown)) = N3.frac (737611632599052089681567446334375664368850387085406968479572729056487597319326074838340724693645563489342295792971557326629969453415839824077474757785857355892933) (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G013082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((737611632599052089681567446334375664368850387085406968479572729056487597319326074838340724693645563489342295792971557326629969453415839824077474757785857355892933 : Int) * 1 + (0 : Int) * 2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408) * (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Int) = (737611632599052089681567446334375664368850387085406968479572729056487597319326074838340724693645563489342295792971557326629969453415839824077474757785857355892933 : Int) * 2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) / ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2))))) + ((q11EdgeS005G013082P02LogUp - q11EdgeS005G013082P02LogDown) / q11EdgeS005G013082P02LogDown)) + ((q11EdgeS005G013082P02LogK : Rat) * L2.hi)) = N3.frac (737611632599052089681567446334375664368850387085406968479572729056487597319326074838340724693645563489342295792971557326629969453415839824077474757785857355892933) (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Nat) := by decide +kernel
  have hInt113 : (288663530526 : Int) * 2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 ≤ (737611632560614298551704617282810858360303875865672144650134526951136144400320903963462524862551106165344175995748918881249152958034906178554213854298163652114235 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (737611632560614298551704617282810858360303875865672144650134526951136144400320903963462524862551106165344175995748918881249152958034906178554213854298163652114235 : Int) * 1099511627776 < ((288663530526 : Int)+1) * 2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) / ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2))))) + ((q11EdgeS005G013082P02LogK : Rat) * L2.lo))) = N3.frac (288663530526) 1099511627776 := root129_rdn_cert (288663530526 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 : Nat) := by decide +kernel
  have hInt117 : ((288663530542 : Int)-1) * 2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 < (737611632599052089681567446334375664368850387085406968479572729056487597319326074838340724693645563489342295792971557326629969453415839824077474757785857355892933 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (737611632599052089681567446334375664368850387085406968479572729056487597319326074838340724693645563489342295792971557326629969453415839824077474757785857355892933 : Int) * 1099511627776 ≤ (288663530542 : Int) * 2809542879574123893563658091979272483502613343353481645733789942858576189477407659635651564574151316174803541368568955777458537956295810137667901147138225925521408 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) / ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2))))) + ((q11EdgeS005G013082P02LogUp - q11EdgeS005G013082P02LogDown) / q11EdgeS005G013082P02LogDown)) + ((q11EdgeS005G013082P02LogK : Rat) * L2.hi))) = N3.frac (288663530542) 1099511627776 := root129_rup_cert (288663530542 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G013082P02LogPositive.lo = N3.frac (144331765263) (549755813888) := by simp only [q11EdgeS005G013082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G013082P02LogPositive.hi = N3.frac (144331765271) (549755813888) := by simp only [q11EdgeS005G013082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (288663530526 : Int) * 549755813888 = (144331765263 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) / ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2))))) + ((q11EdgeS005G013082P02LogK : Rat) * L2.lo))) = q11EdgeS005G013082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (288663530542 : Int) * 549755813888 = (144331765271 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P02LogY * q11EdgeS005G013082P02LogP6) / ((1 : Rat) - (q11EdgeS005G013082P02LogY ^ 2))))) + ((q11EdgeS005G013082P02LogUp - q11EdgeS005G013082P02LogDown) / q11EdgeS005G013082P02LogDown)) + ((q11EdgeS005G013082P02LogK : Rat) * L2.hi))) = q11EdgeS005G013082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G013082P02LogValue : QI := ⟨((144331765263 : Rat) / 549755813888), ((144331765271 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082P02LogValue_exact : logI q11EdgeS005G013082P02LogArgument = q11EdgeS005G013082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082P02LogArgument q11EdgeS005G013082P02LogK q11EdgeS005G013082P02LogPositive q11EdgeS005G013082P02LogValue q11EdgeS005G013082P02LogK_exact q11EdgeS005G013082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P02LogArgument = N3.frac (59035137173491094021798253251107595406761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (59035137173491094021798253251107595406761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P02LogPositive.lo = N3.frac (144331765263) (549755813888) := by simp only [q11EdgeS005G013082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082P02LogPositive.hi = N3.frac (144331765271) (549755813888) := by simp only [q11EdgeS005G013082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082P02LogValue.lo = N3.frac (144331765263) (549755813888) := by simp only [q11EdgeS005G013082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082P02LogValue.hi = N3.frac (144331765271) (549755813888) := by simp only [q11EdgeS005G013082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (144331765263 : Int) * 549755813888 = (144331765263 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P02LogPositive.lo = q11EdgeS005G013082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (144331765271 : Int) * 549755813888 = (144331765271 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082P02LogPositive.hi = q11EdgeS005G013082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082P02AtanMagnitude : Rat := ((61188735482554327181 : Rat) / 235140544831250000000)
def q11EdgeS005G013082P02AtanReduced : Rat := ((61188735482554327181 : Rat) / 235140544831250000000)
def q11EdgeS005G013082P02AtanRatio : Rat := ((9614397098967308724 : Rat) / 1001750914807554327181)
def q11EdgeS005G013082P02AtanDown : Rat := ((10552664587 : Rat) / 1099511627776)
def q11EdgeS005G013082P02AtanUp : Rat := ((2638166147 : Rat) / 274877906944)
def q11EdgeS005G013082P02AtanIndex : Nat := 1
theorem q11EdgeS005G013082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082P02AtanArgument = q11EdgeS005G013082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082P02AtanArgument = N3.frac (61188735482554327181) (235140544831250000000) := by simp only [q11EdgeS005G013082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 235140544831250000000 ≤ (61188735482554327181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G013082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P02AtanMagnitude = N3.frac (61188735482554327181) (235140544831250000000) := by simp only [q11EdgeS005G013082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (61188735482554327181 : Int) * 235140544831250000000 = (61188735482554327181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P02AtanArgument = q11EdgeS005G013082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082P02AtanMagnitude = q11EdgeS005G013082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G013082P02AtanMagnitude = N3.frac (61188735482554327181) (235140544831250000000) := by simp only [q11EdgeS005G013082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (61188735482554327181 : Int) * 1 ≤ (1 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P02AtanReduced = N3.frac (61188735482554327181) (235140544831250000000) := by simp only [q11EdgeS005G013082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (61188735482554327181 : Int) * 235140544831250000000 = (61188735482554327181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P02AtanMagnitude = q11EdgeS005G013082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P02AtanIndex_exact : atIdx q11EdgeS005G013082P02AtanReduced = q11EdgeS005G013082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G013082P02AtanReduced = N3.frac (61188735482554327181) (235140544831250000000) := by simp only [q11EdgeS005G013082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 235140544831250000000 ≤ (61188735482554327181 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (61188735482554327181 : Int) * 8 < (3 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G013082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G013082P02AtanIndex]
theorem q11EdgeS005G013082P02AtanRatio_exact : (q11EdgeS005G013082P02AtanReduced - (q11EdgeS005G013082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082P02AtanReduced * ((q11EdgeS005G013082P02AtanIndex : Rat) / 4)) = q11EdgeS005G013082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G013082P02AtanReduced = N3.frac (61188735482554327181) (235140544831250000000) := by simp only [q11EdgeS005G013082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G013082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G013082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((61188735482554327181 : Int) * 4 - (1 : Int) * 235140544831250000000) * (235140544831250000000 : Int) = (2403599274741827181 : Int) * 235140544831250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082P02AtanReduced - ((q11EdgeS005G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2403599274741827181) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61188735482554327181 : Int) * (1 : Int) * (940562179325000000000 : Int) = (61188735482554327181 : Int) * 235140544831250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P02AtanReduced * ((q11EdgeS005G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (61188735482554327181) (940562179325000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 940562179325000000000 + (61188735482554327181 : Int) * 1) * (940562179325000000000 : Int) = (1001750914807554327181 : Int) * 1 * 940562179325000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082P02AtanReduced * ((q11EdgeS005G013082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1001750914807554327181) (940562179325000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1001750914807554327181 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1001750914807554327181 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2403599274741827181 : Int) * 940562179325000000000 * (1001750914807554327181 : Int) = (9614397098967308724 : Int) * 235140544831250000000 * (1001750914807554327181 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082P02AtanReduced - ((q11EdgeS005G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P02AtanReduced * ((q11EdgeS005G013082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9614397098967308724) (1001750914807554327181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082P02AtanRatio = N3.frac (9614397098967308724) (1001750914807554327181) := by simp only [q11EdgeS005G013082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1001750914807554327181 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1001750914807554327181 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (9614397098967308724 : Int) * 1001750914807554327181 = (9614397098967308724 : Int) * 1001750914807554327181 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082P02AtanReduced - ((q11EdgeS005G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P02AtanReduced * ((q11EdgeS005G013082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082P02AtanDown_exact : rdn q11EdgeS005G013082P02AtanRatio = q11EdgeS005G013082P02AtanDown := by
  have hBridge1 : q11EdgeS005G013082P02AtanRatio = N3.frac (9614397098967308724) (1001750914807554327181) := by simp only [q11EdgeS005G013082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1001750914807554327181 : Nat) := by decide +kernel
  have hInt3 : (10552664587 : Int) * 1001750914807554327181 ≤ (9614397098967308724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9614397098967308724 : Int) * 1099511627776 < ((10552664587 : Int)+1) * 1001750914807554327181 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082P02AtanRatio) = N3.frac (10552664587) 1099511627776 := root129_rdn_cert (10552664587 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10552664587 : Int) * 1099511627776 = (10552664587 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082P02AtanRatio) = q11EdgeS005G013082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082P02AtanUp_exact : rup q11EdgeS005G013082P02AtanRatio = q11EdgeS005G013082P02AtanUp := by
  have hBridge1 : q11EdgeS005G013082P02AtanRatio = N3.frac (9614397098967308724) (1001750914807554327181) := by simp only [q11EdgeS005G013082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1001750914807554327181 : Nat) := by decide +kernel
  have hInt3 : ((10552664588 : Int)-1) * 1001750914807554327181 < (9614397098967308724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9614397098967308724 : Int) * 1099511627776 ≤ (10552664588 : Int) * 1001750914807554327181 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082P02AtanRatio) = N3.frac (10552664588) 1099511627776 := root129_rup_cert (10552664588 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P02AtanUp = N3.frac (2638166147) (274877906944) := by simp only [q11EdgeS005G013082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10552664588 : Int) * 274877906944 = (2638166147 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082P02AtanRatio) = q11EdgeS005G013082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082P02AtanH0 : Rat := ((8947221113526053031954054172472933693187268913064773378462149146996059888124555146417502703574519076799776399309494875484413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G013082P02AtanH1 : Rat := ((2466928685044650210591309262736770827045377308387116827169516909967414893161976190530833438344609883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G013082P02AtanH2 : Rat := ((1224344459934554827169565160587877687955779844622661977978637243559795952013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G013082P02AtanH3 : Rat := ((144678296794835219974237668611251610849886411422479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G013082P02AtanH4 : Rat := ((13297181787191949406842815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G013082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P02AtanP1 : Rat := ((111358729885723880569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G013082P02AtanP2 : Rat := ((12400766721761612954730066212208175763761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G013082P02AtanP3 : Rat := ((1380933631744525082458287237481483105836365699715808322260009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G013082P02AtanP4 : Rat := ((153779015287550261008178223537768001756256249082348435846589737435281475680865121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G013082P02AtanP5 : Rat := ((17124635825498912760057578152436154569479073944505830361788173983065471895133867627847865391201733849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G013082P02AtanP6 : Rat := ((1906977695283123612533711600202046931556476112852092705146543047073681148280603841244559158402290928279270896057400680081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G013082P02AtanH6_exact : hsum (-q11EdgeS005G013082P02AtanDown ^ 2) 6 0 = q11EdgeS005G013082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge8 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (-111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082P02AtanH5_exact : hsum (-q11EdgeS005G013082P02AtanDown ^ 2) 5 1 = q11EdgeS005G013082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge8 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (-111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-111358729885723880569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH6)) = q11EdgeS005G013082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P02AtanDown ^ 2) 5 0 q11EdgeS005G013082P02AtanH6 q11EdgeS005G013082P02AtanH5 q11EdgeS005G013082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aba1d9861d031f6c : q11EdgeS005G013082P02AtanH4 = N3.frac (13297181787191949406842815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanH4_exact : hsum (-q11EdgeS005G013082P02AtanDown ^ 2) 4 2 = q11EdgeS005G013082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge8 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (-111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P02AtanH4 = N3.frac (13297181787191949406842815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aba1d9861d031f6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-111358729885723880569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-111358729885723880569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH5) = N3.frac (-111358729885723880569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-111358729885723880569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297181787191949406842815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH5)) = N3.frac (13297181787191949406842815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297181787191949406842815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297181787191949406842815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH5)) = q11EdgeS005G013082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P02AtanDown ^ 2) 4 1 q11EdgeS005G013082P02AtanH5 q11EdgeS005G013082P02AtanH4 q11EdgeS005G013082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_294a8da9cc08a47a : q11EdgeS005G013082P02AtanH3 = N3.frac (144678296794835219974237668611251610849886411422479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanH3_exact : hsum (-q11EdgeS005G013082P02AtanDown ^ 2) 3 3 = q11EdgeS005G013082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge8 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (-111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P02AtanH3 = N3.frac (144678296794835219974237668611251610849886411422479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_294a8da9cc08a47a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P02AtanH4 = N3.frac (13297181787191949406842815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aba1d9861d031f6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-111358729885723880569 : Int) * (13297181787191949406842815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1480757274881275418161403951486870864415761735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH4) = N3.frac (-1480757274881275418161403951486870864415761735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1480757274881275418161403951486870864415761735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144678296794835219974237668611251610849886411422479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH4)) = N3.frac (144678296794835219974237668611251610849886411422479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144678296794835219974237668611251610849886411422479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144678296794835219974237668611251610849886411422479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH4)) = q11EdgeS005G013082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P02AtanDown ^ 2) 3 2 q11EdgeS005G013082P02AtanH4 q11EdgeS005G013082P02AtanH3 q11EdgeS005G013082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c16bb8cd6a6a9ec6 : q11EdgeS005G013082P02AtanH2 = N3.frac (1224344459934554827169565160587877687955779844622661977978637243559795952013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanH2_exact : hsum (-q11EdgeS005G013082P02AtanDown ^ 2) 2 4 = q11EdgeS005G013082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge8 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (-111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P02AtanH2 = N3.frac (1224344459934554827169565160587877687955779844622661977978637243559795952013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c16bb8cd6a6a9ec6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P02AtanH3 = N3.frac (144678296794835219974237668611251610849886411422479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_294a8da9cc08a47a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-111358729885723880569 : Int) * (144678296794835219974237668611251610849886411422479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-16111191373102646332001485392968702533299182428391999927170787197910551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH3) = N3.frac (-16111191373102646332001485392968702533299182428391999927170787197910551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-16111191373102646332001485392968702533299182428391999927170787197910551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224344459934554827169565160587877687955779844622661977978637243559795952013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH3)) = N3.frac (1224344459934554827169565160587877687955779844622661977978637243559795952013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224344459934554827169565160587877687955779844622661977978637243559795952013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224344459934554827169565160587877687955779844622661977978637243559795952013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH3)) = q11EdgeS005G013082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P02AtanDown ^ 2) 2 3 q11EdgeS005G013082P02AtanH3 q11EdgeS005G013082P02AtanH2 q11EdgeS005G013082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_660dc73a1a96b672 : q11EdgeS005G013082P02AtanH1 = N3.frac (2466928685044650210591309262736770827045377308387116827169516909967414893161976190530833438344609883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanH1_exact : hsum (-q11EdgeS005G013082P02AtanDown ^ 2) 1 5 = q11EdgeS005G013082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge8 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (-111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P02AtanH1 = N3.frac (2466928685044650210591309262736770827045377308387116827169516909967414893161976190530833438344609883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_660dc73a1a96b672
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P02AtanH2 = N3.frac (1224344459934554827169565160587877687955779844622661977978637243559795952013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c16bb8cd6a6a9ec6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-111358729885723880569 : Int) * (1224344459934554827169565160587877687955779844622661977978637243559795952013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-136341444000934574940807889061865320746414934817122119316147067248890114663644745687772067135397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH2) = N3.frac (-136341444000934574940807889061865320746414934817122119316147067248890114663644745687772067135397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-136341444000934574940807889061865320746414934817122119316147067248890114663644745687772067135397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466928685044650210591309262736770827045377308387116827169516909967414893161976190530833438344609883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH2)) = N3.frac (2466928685044650210591309262736770827045377308387116827169516909967414893161976190530833438344609883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466928685044650210591309262736770827045377308387116827169516909967414893161976190530833438344609883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466928685044650210591309262736770827045377308387116827169516909967414893161976190530833438344609883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH2)) = q11EdgeS005G013082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P02AtanDown ^ 2) 1 4 q11EdgeS005G013082P02AtanH2 q11EdgeS005G013082P02AtanH1 q11EdgeS005G013082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8ca431911c9779a0 : q11EdgeS005G013082P02AtanH0 = N3.frac (8947221113526053031954054172472933693187268913064773378462149146996059888124555146417502703574519076799776399309494875484413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanH0_exact : hsum (-q11EdgeS005G013082P02AtanDown ^ 2) 0 6 = q11EdgeS005G013082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge8 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (-111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P02AtanH0 = N3.frac (8947221113526053031954054172472933693187268913064773378462149146996059888124555146417502703574519076799776399309494875484413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ca431911c9779a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P02AtanH1 = N3.frac (2466928685044650210591309262736770827045377308387116827169516909967414893161976190530833438344609883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_660dc73a1a96b672
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-111358729885723880569 : Int) * (2466928685044650210591309262736770827045377308387116827169516909967414893161976190530833438344609883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-274714045085231203705758517502451365161659088486093496085523417284122163799592974218445541158509125628091576075189063427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH1) = N3.frac (-274714045085231203705758517502451365161659088486093496085523417284122163799592974218445541158509125628091576075189063427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-274714045085231203705758517502451365161659088486093496085523417284122163799592974218445541158509125628091576075189063427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947221113526053031954054172472933693187268913064773378462149146996059888124555146417502703574519076799776399309494875484413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH1)) = N3.frac (8947221113526053031954054172472933693187268913064773378462149146996059888124555146417502703574519076799776399309494875484413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947221113526053031954054172472933693187268913064773378462149146996059888124555146417502703574519076799776399309494875484413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947221113526053031954054172472933693187268913064773378462149146996059888124555146417502703574519076799776399309494875484413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P02AtanDown ^ 2)) * q11EdgeS005G013082P02AtanH1)) = q11EdgeS005G013082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P02AtanDown ^ 2) 0 5 q11EdgeS005G013082P02AtanH1 q11EdgeS005G013082P02AtanH0 q11EdgeS005G013082P02AtanH1_exact hBridge33
theorem q11EdgeS005G013082P02AtanP0_exact : (q11EdgeS005G013082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G013082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d27ec710ff13cb5b : q11EdgeS005G013082P02AtanP1 = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanP1_exact : (q11EdgeS005G013082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G013082P02AtanP1 = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d27ec710ff13cb5b
  have hBridge2 : q11EdgeS005G013082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge10 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (111358729885723880569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P02AtanP0 * (q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111358729885723880569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (111358729885723880569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P02AtanP0 * (q11EdgeS005G013082P02AtanDown ^ 2)) = q11EdgeS005G013082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02AtanDown ^ 2) 0 q11EdgeS005G013082P02AtanP0 q11EdgeS005G013082P02AtanP1 q11EdgeS005G013082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a9185b53f4458f2 : q11EdgeS005G013082P02AtanP2 = N3.frac (12400766721761612954730066212208175763761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanP2_exact : (q11EdgeS005G013082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G013082P02AtanP2 = N3.frac (12400766721761612954730066212208175763761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a9185b53f4458f2
  have hBridge2 : q11EdgeS005G013082P02AtanP1 = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d27ec710ff13cb5b
  have hBridge3 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge10 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111358729885723880569 : Int) * (111358729885723880569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12400766721761612954730066212208175763761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P02AtanP1 * (q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (12400766721761612954730066212208175763761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12400766721761612954730066212208175763761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12400766721761612954730066212208175763761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P02AtanP1 * (q11EdgeS005G013082P02AtanDown ^ 2)) = q11EdgeS005G013082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02AtanDown ^ 2) 1 q11EdgeS005G013082P02AtanP1 q11EdgeS005G013082P02AtanP2 q11EdgeS005G013082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac3b3b79570afb18 : q11EdgeS005G013082P02AtanP3 = N3.frac (1380933631744525082458287237481483105836365699715808322260009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanP3_exact : (q11EdgeS005G013082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G013082P02AtanP3 = N3.frac (1380933631744525082458287237481483105836365699715808322260009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac3b3b79570afb18
  have hBridge2 : q11EdgeS005G013082P02AtanP2 = N3.frac (12400766721761612954730066212208175763761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a9185b53f4458f2
  have hBridge3 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge10 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12400766721761612954730066212208175763761 : Int) * (111358729885723880569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1380933631744525082458287237481483105836365699715808322260009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P02AtanP2 * (q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (1380933631744525082458287237481483105836365699715808322260009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1380933631744525082458287237481483105836365699715808322260009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1380933631744525082458287237481483105836365699715808322260009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P02AtanP2 * (q11EdgeS005G013082P02AtanDown ^ 2)) = q11EdgeS005G013082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02AtanDown ^ 2) 2 q11EdgeS005G013082P02AtanP2 q11EdgeS005G013082P02AtanP3 q11EdgeS005G013082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5dda06555375a2e8 : q11EdgeS005G013082P02AtanP4 = N3.frac (153779015287550261008178223537768001756256249082348435846589737435281475680865121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanP4_exact : (q11EdgeS005G013082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G013082P02AtanP4 = N3.frac (153779015287550261008178223537768001756256249082348435846589737435281475680865121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5dda06555375a2e8
  have hBridge2 : q11EdgeS005G013082P02AtanP3 = N3.frac (1380933631744525082458287237481483105836365699715808322260009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac3b3b79570afb18
  have hBridge3 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge10 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1380933631744525082458287237481483105836365699715808322260009 : Int) * (111358729885723880569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (153779015287550261008178223537768001756256249082348435846589737435281475680865121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P02AtanP3 * (q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (153779015287550261008178223537768001756256249082348435846589737435281475680865121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153779015287550261008178223537768001756256249082348435846589737435281475680865121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (153779015287550261008178223537768001756256249082348435846589737435281475680865121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P02AtanP3 * (q11EdgeS005G013082P02AtanDown ^ 2)) = q11EdgeS005G013082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02AtanDown ^ 2) 3 q11EdgeS005G013082P02AtanP3 q11EdgeS005G013082P02AtanP4 q11EdgeS005G013082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_16bd88e375d378ad : q11EdgeS005G013082P02AtanP5 = N3.frac (17124635825498912760057578152436154569479073944505830361788173983065471895133867627847865391201733849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanP5_exact : (q11EdgeS005G013082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G013082P02AtanP5 = N3.frac (17124635825498912760057578152436154569479073944505830361788173983065471895133867627847865391201733849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16bd88e375d378ad
  have hBridge2 : q11EdgeS005G013082P02AtanP4 = N3.frac (153779015287550261008178223537768001756256249082348435846589737435281475680865121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5dda06555375a2e8
  have hBridge3 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge10 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153779015287550261008178223537768001756256249082348435846589737435281475680865121 : Int) * (111358729885723880569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17124635825498912760057578152436154569479073944505830361788173983065471895133867627847865391201733849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P02AtanP4 * (q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (17124635825498912760057578152436154569479073944505830361788173983065471895133867627847865391201733849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17124635825498912760057578152436154569479073944505830361788173983065471895133867627847865391201733849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17124635825498912760057578152436154569479073944505830361788173983065471895133867627847865391201733849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P02AtanP4 * (q11EdgeS005G013082P02AtanDown ^ 2)) = q11EdgeS005G013082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02AtanDown ^ 2) 4 q11EdgeS005G013082P02AtanP4 q11EdgeS005G013082P02AtanP5 q11EdgeS005G013082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8e7ee0568cc51063 : q11EdgeS005G013082P02AtanP6 = N3.frac (1906977695283123612533711600202046931556476112852092705146543047073681148280603841244559158402290928279270896057400680081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanP6_exact : (q11EdgeS005G013082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G013082P02AtanP6 = N3.frac (1906977695283123612533711600202046931556476112852092705146543047073681148280603841244559158402290928279270896057400680081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8e7ee0568cc51063
  have hBridge2 : q11EdgeS005G013082P02AtanP5 = N3.frac (17124635825498912760057578152436154569479073944505830361788173983065471895133867627847865391201733849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16bd88e375d378ad
  have hBridge3 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10552664587 : Int) * (10552664587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111358729885723880569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P02AtanDown ^ 2) = (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanDown) := pow_two q11EdgeS005G013082P02AtanDown
  have hBridge10 : (q11EdgeS005G013082P02AtanDown ^ 2) = N3.frac (111358729885723880569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17124635825498912760057578152436154569479073944505830361788173983065471895133867627847865391201733849 : Int) * (111358729885723880569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1906977695283123612533711600202046931556476112852092705146543047073681148280603841244559158402290928279270896057400680081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P02AtanP5 * (q11EdgeS005G013082P02AtanDown ^ 2)) = N3.frac (1906977695283123612533711600202046931556476112852092705146543047073681148280603841244559158402290928279270896057400680081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1906977695283123612533711600202046931556476112852092705146543047073681148280603841244559158402290928279270896057400680081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1906977695283123612533711600202046931556476112852092705146543047073681148280603841244559158402290928279270896057400680081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P02AtanP5 * (q11EdgeS005G013082P02AtanDown ^ 2)) = q11EdgeS005G013082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P02AtanDown ^ 2) 5 q11EdgeS005G013082P02AtanP5 q11EdgeS005G013082P02AtanP6 q11EdgeS005G013082P02AtanP5_exact hBridge19
def q11EdgeS005G013082P02AtanSeries : QI := ⟨((1483861306141602067616243942666922042510629519910466661096812364589062935358035030464403081289469439292079628466029919942016531406183261450143782115098390609773 : Rat) / (45045 * 2 ^ 520)), ((1483861306282221231065227952186719322693414405318005951997227897947418848181821111435374609843566227712827599036896324532146613905959214377119549332881223008403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G013082P02AtanShifted : QI := ⟨((3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G013082P02AtanPositive : QI := ⟨((3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G013082P02AtanValue : QI := ⟨((139954614627 : Rat) / 549755813888), ((34988653657 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_0394fe28c85d0728 : q11EdgeS005G013082P02AtanSeries.lo = N3.frac (1483861306141602067616243942666922042510629519910466661096812364589062935358035030464403081289469439292079628466029919942016531406183261450143782115098390609773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_953b030b9d9ed7d3 : q11EdgeS005G013082P02AtanSeries.hi = N3.frac (1483861306282221231065227952186719322693414405318005951997227897947418848181821111435374609843566227712827599036896324532146613905959214377119549332881223008403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanSeries_exact : atser q11EdgeS005G013082P02AtanRatio = q11EdgeS005G013082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082P02AtanRatio q11EdgeS005G013082P02AtanDown q11EdgeS005G013082P02AtanUp q11EdgeS005G013082P02AtanH0 q11EdgeS005G013082P02AtanP6 q11EdgeS005G013082P02AtanSeries
    q11EdgeS005G013082P02AtanDown_exact q11EdgeS005G013082P02AtanUp_exact q11EdgeS005G013082P02AtanH0_exact q11EdgeS005G013082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P02AtanDown = N3.frac (10552664587) (1099511627776) := by simp only [q11EdgeS005G013082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P02AtanUp = N3.frac (2638166147) (274877906944) := by simp only [q11EdgeS005G013082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P02AtanH0 = N3.frac (8947221113526053031954054172472933693187268913064773378462149146996059888124555146417502703574519076799776399309494875484413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ca431911c9779a0
  have hBridge7 : q11EdgeS005G013082P02AtanP6 = N3.frac (1906977695283123612533711600202046931556476112852092705146543047073681148280603841244559158402290928279270896057400680081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8e7ee0568cc51063
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10552664587 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G013082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10552664587 : Int) * (8947221113526053031954054172472933693187268913064773378462149146996059888124555146417502703574519076799776399309494875484413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (94417023396765086532185526876934717600096415818144615668077869823417578609943174938728580696987585777300933698511677825382339535582431 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanH0) = N3.frac (94417023396765086532185526876934717600096415818144615668077869823417578609943174938728580696987585777300933698511677825382339535582431) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10552664587 : Int) * (1906977695283123612533711600202046931556476112852092705146543047073681148280603841244559158402290928279270896057400680081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (20123695993213095484728007747123242699548038266605694258440957458325509033190224094477629437298378978524018831004690075960484991547 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanP6) = N3.frac (20123695993213095484728007747123242699548038266605694258440957458325509033190224094477629437298378978524018831004690075960484991547) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (20123695993213095484728007747123242699548038266605694258440957458325509033190224094477629437298378978524018831004690075960484991547 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (20123695993213095484728007747123242699548038266605694258440957458325509033190224094477629437298378978524018831004690075960484991547 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanP6) / (13 : Rat)) = N3.frac (20123695993213095484728007747123242699548038266605694258440957458325509033190224094477629437298378978524018831004690075960484991547) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((94417023396765086532185526876934717600096415818144615668077869823417578609943174938728580696987585777300933698511677825382339535582431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (20123695993213095484728007747123242699548038266605694258440957458325509033190224094477629437298378978524018831004690075960484991547 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1483861306141602067616243942666922042510629519910466661096812364589062935358035030464403081289469439292079628466029919942016531406183261450143782115098390609773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanH0) - ((q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanP6) / (13 : Rat))) = N3.frac (1483861306141602067616243942666922042510629519910466661096812364589062935358035030464403081289469439292079628466029919942016531406183261450143782115098390609773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((94417023396765086532185526876934717600096415818144615668077869823417578609943174938728580696987585777300933698511677825382339535582431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (20123695993213095484728007747123242699548038266605694258440957458325509033190224094477629437298378978524018831004690075960484991547 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1483861306141602067616244082124135275477381229075560348660884272456968122935496241460238267485247039300332603196001920419782852577633760312646008521259382030483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanH0) + ((q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanP6) / (13 : Rat))) = N3.frac (1483861306141602067616244082124135275477381229075560348660884272456968122935496241460238267485247039300332603196001920419782852577633760312646008521259382030483) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2638166147 : Int) * 1099511627776 - (10552664587 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G013082P02AtanUp - q11EdgeS005G013082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1483861306141602067616244082124135275477381229075560348660884272456968122935496241460238267485247039300332603196001920419782852577633760312646008521259382030483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1483861306282221231065227952186719322693414405318005951997227897947418848181821111435374609843566227712827599036896324532146613905959214377119549332881223008403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanH0) + ((q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P02AtanUp - q11EdgeS005G013082P02AtanDown)) = N3.frac (1483861306282221231065227952186719322693414405318005951997227897947418848181821111435374609843566227712827599036896324532146613905959214377119549332881223008403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G013082P02AtanSeries.lo = N3.frac (1483861306141602067616243942666922042510629519910466661096812364589062935358035030464403081289469439292079628466029919942016531406183261450143782115098390609773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0394fe28c85d0728
  have hBridge52 : q11EdgeS005G013082P02AtanSeries.hi = N3.frac (1483861306282221231065227952186719322693414405318005951997227897947418848181821111435374609843566227712827599036896324532146613905959214377119549332881223008403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_953b030b9d9ed7d3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1483861306141602067616243942666922042510629519910466661096812364589062935358035030464403081289469439292079628466029919942016531406183261450143782115098390609773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1483861306141602067616243942666922042510629519910466661096812364589062935358035030464403081289469439292079628466029919942016531406183261450143782115098390609773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanH0) - ((q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanP6) / (13 : Rat))) = q11EdgeS005G013082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1483861306282221231065227952186719322693414405318005951997227897947418848181821111435374609843566227712827599036896324532146613905959214377119549332881223008403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1483861306282221231065227952186719322693414405318005951997227897947418848181821111435374609843566227712827599036896324532146613905959214377119549332881223008403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanH0) + ((q11EdgeS005G013082P02AtanDown * q11EdgeS005G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P02AtanUp - q11EdgeS005G013082P02AtanDown)) = q11EdgeS005G013082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a4d63a4fcc422d86 : q11EdgeS005G013082P02AtanShifted.lo = N3.frac (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0cd60a28dc03735 : q11EdgeS005G013082P02AtanShifted.hi = N3.frac (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanShifted_exact : atanS q11EdgeS005G013082P02AtanReduced = q11EdgeS005G013082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082P02AtanReduced q11EdgeS005G013082P02AtanRatio q11EdgeS005G013082P02AtanIndex q11EdgeS005G013082P02AtanSeries q11EdgeS005G013082P02AtanShifted
    q11EdgeS005G013082P02AtanIndex_exact q11EdgeS005G013082P02AtanRatio_exact q11EdgeS005G013082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P02AtanSeries.lo = N3.frac (1483861306141602067616243942666922042510629519910466661096812364589062935358035030464403081289469439292079628466029919942016531406183261450143782115098390609773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0394fe28c85d0728
  have hBridge9 : q11EdgeS005G013082P02AtanSeries.hi = N3.frac (1483861306282221231065227952186719322693414405318005951997227897947418848181821111435374609843566227712827599036896324532146613905959214377119549332881223008403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_953b030b9d9ed7d3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1483861306141602067616243942666922042510629519910466661096812364589062935358035030464403081289469439292079628466029919942016531406183261450143782115098390609773 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G013082P02AtanSeries.lo) = N3.frac (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1483861306282221231065227952186719322693414405318005951997227897947418848181821111435374609843566227712827599036896324532146613905959214377119549332881223008403 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G013082P02AtanSeries.hi) = N3.frac (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082P02AtanShifted.lo = N3.frac (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4d63a4fcc422d86
  have hBridge21 : q11EdgeS005G013082P02AtanShifted.hi = N3.frac (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0cd60a28dc03735
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G013082P02AtanSeries.lo) = q11EdgeS005G013082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G013082P02AtanSeries.hi) = q11EdgeS005G013082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f59322d86dac0f3e : q11EdgeS005G013082P02AtanPositive.lo = N3.frac (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_278b146e3c0d5139 : q11EdgeS005G013082P02AtanPositive.hi = N3.frac (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P02AtanPositive_exact : atanP q11EdgeS005G013082P02AtanMagnitude = q11EdgeS005G013082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082P02AtanMagnitude q11EdgeS005G013082P02AtanReduced q11EdgeS005G013082P02AtanShifted q11EdgeS005G013082P02AtanPositive
    q11EdgeS005G013082P02AtanReduced_exact q11EdgeS005G013082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P02AtanMagnitude = N3.frac (61188735482554327181) (235140544831250000000) := by simp only [q11EdgeS005G013082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (61188735482554327181 : Int) * 1 ≤ (1 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P02AtanShifted.lo = N3.frac (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4d63a4fcc422d86
  have hBridge10 : q11EdgeS005G013082P02AtanShifted.hi = N3.frac (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0cd60a28dc03735
  have hBridge11 : q11EdgeS005G013082P02AtanPositive.lo = N3.frac (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f59322d86dac0f3e
  have hBridge12 : q11EdgeS005G013082P02AtanPositive.hi = N3.frac (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_278b146e3c0d5139
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G013082P02AtanShifted.lo = q11EdgeS005G013082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G013082P02AtanShifted.hi = q11EdgeS005G013082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G013082P02AtanValue_exact : atanI q11EdgeS005G013082P02AtanArgument = q11EdgeS005G013082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082P02AtanArgument q11EdgeS005G013082P02AtanMagnitude q11EdgeS005G013082P02AtanPositive q11EdgeS005G013082P02AtanValue
    q11EdgeS005G013082P02AtanMagnitude_exact q11EdgeS005G013082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P02AtanArgument = N3.frac (61188735482554327181) (235140544831250000000) := by simp only [q11EdgeS005G013082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 235140544831250000000 ≤ (61188735482554327181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G013082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P02AtanPositive.lo = N3.frac (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f59322d86dac0f3e
  have hBridge10 : q11EdgeS005G013082P02AtanPositive.hi = N3.frac (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_278b146e3c0d5139
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (279909229254 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9291892118241296119406752607473059994953379061381724790696006878252143046908752650210307265068482254965077850381706920706365921206412128388964260016055040516075137647062810624 rfl
  have hInt13 : (3753719488090127735837538652759784026144858691421123096088419697499051044753061899088158098275124925324421672576361535728576656464454385165240771790561330611176752252973597149 : Int) * 1099511627776 < ((279909229254 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5453095875026874934067660381886860386206485035019260553531479089336891638996103882261382865813553020921091218270887419154653210904528624619754092510289151483924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G013082P02AtanPositive.lo) = N3.frac (279909229254) 1099511627776 := root129_rdn_cert (279909229254 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((279909229256 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9291892150665882242587159874799637146497515367745832348171235433258305287953676081668223914657259410898552073330046706691765546063112199110789550730918107127606546583789764607 rfl
  have hInt17 : (3753719488103538224324611484878808359602247054963885914269678590173812922288878061911833666021310629106370588971974407377277598966133348652604389417441029232847226982928629283 : Int) * 1099511627776 ≤ (279909229256 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5453095842602288810887253114560283234662348728655152996056250534330729397951180450803466216224775864987616995322547633169253586047828553897928801795426084872393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G013082P02AtanPositive.hi) = N3.frac (279909229256) 1099511627776 := root129_rup_cert (279909229256 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G013082P02AtanValue.lo = N3.frac (139954614627) (549755813888) := by simp only [q11EdgeS005G013082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G013082P02AtanValue.hi = N3.frac (34988653657) (137438953472) := by simp only [q11EdgeS005G013082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (279909229254 : Int) * 549755813888 = (139954614627 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G013082P02AtanPositive.lo) = q11EdgeS005G013082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (279909229256 : Int) * 137438953472 = (34988653657 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G013082P02AtanPositive.hi) = q11EdgeS005G013082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G013082P02 : EV := ⟨⟨((17297977907 : Rat) / 549755813888), ((8648988955 : Rat) / 274877906944)⟩, ⟨((144331765263 : Rat) / 1099511627776), ((144331765271 : Rat) / 1099511627776)⟩, ⟨((139954614627 : Rat) / 549755813888), ((34988653657 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G013082P02AtU_exact : edge q11EdgeS005G013082P02U q11EdgeS005G013082Y = q11EdgeS005G013082P02 := by
  refine q11Edge082_exact q11EdgeS005G013082P02U q11EdgeS005G013082Y q11EdgeS005G013082P02LogArgument q11EdgeS005G013082P02AtanArgument q11EdgeS005G013082P02LogValue q11EdgeS005G013082P02AtanValue q11EdgeS005G013082P02
    q11EdgeS005G013082P02LogArgument_exact q11EdgeS005G013082P02AtanArgument_exact q11EdgeS005G013082P02LogValue_exact q11EdgeS005G013082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P02U = N3.frac (61188735482554327181) (213081574157867845000) := by simp only [q11EdgeS005G013082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 213081574157867845000 ≤ (61188735482554327181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G013082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082P02LogValue.lo = N3.frac (144331765263) (549755813888) := by simp only [q11EdgeS005G013082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082P02LogValue.hi = N3.frac (144331765271) (549755813888) := by simp only [q11EdgeS005G013082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (144331765263 : Int) * (1099511627776 : Int) = (144331765263 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.lo) = N3.frac (144331765263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (144331765271 : Int) * (1099511627776 : Int) = (144331765271 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.hi) = N3.frac (144331765271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082P02AtanValue.lo = N3.frac (139954614627) (549755813888) := by simp only [q11EdgeS005G013082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082P02AtanValue.hi = N3.frac (34988653657) (137438953472) := by simp only [q11EdgeS005G013082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((144331765263 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-955179862513 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.lo) - (1 : Rat)) = N3.frac (-955179862513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (61188735482554327181 : Int) * (-955179862513 : Int) * (234285668451389730653439262720000 : Int) = (-58446247945570566946800798865853 : Int) * 213081574157867845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.lo) - (1 : Rat))) = N3.frac (-58446247945570566946800798865853) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (139954614627 : Int) * (1464285427821185816583995392 : Int) = (411362554188005131208671875 : Int) * 42616314831573569 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082P02AtanValue.lo) = N3.frac (411362554188005131208671875) (1464285427821185816583995392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-58446247945570566946800798865853 : Int) * 1464285427821185816583995392 + (411362554188005131208671875 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (7371760724510254046586701134147 : Int) * 234285668451389730653439262720000 * 1464285427821185816583995392 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P02AtanValue.lo)) = N3.frac (7371760724510254046586701134147) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((144331765271 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-955179862505 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.hi) - (1 : Rat)) = N3.frac (-955179862505) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (46857133690277946130687852544000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (61188735482554327181 : Int) * (-955179862505 : Int) * (46857133690277946130687852544000 : Int) = (-11689249589016211412588072849681 : Int) * 213081574157867845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.hi) - (1 : Rat))) = N3.frac (-11689249589016211412588072849681) (46857133690277946130687852544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (366071356955296454145998848 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (34988653657 : Int) * (366071356955296454145998848 : Int) = (102840638547736097004765625 : Int) * 42616314831573569 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082P02AtanValue.hi) = N3.frac (102840638547736097004765625) (366071356955296454145998848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (46857133690277946130687852544000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (366071356955296454145998848 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (46857133690277946130687852544000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-11689249589016211412588072849681 : Int) * 366071356955296454145998848 + (102840638547736097004765625 : Int) * 46857133690277946130687852544000) * (46857133690277946130687852544000 : Int) = (1474352145094009004021927150319 : Int) * 46857133690277946130687852544000 * 366071356955296454145998848 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P02AtanValue.hi)) = N3.frac (1474352145094009004021927150319) (46857133690277946130687852544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt79 : (34595955814 : Int) * 234285668451389730653439262720000 ≤ (7371760724510254046586701134147 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (7371760724510254046586701134147 : Int) * 1099511627776 < ((34595955814 : Int)+1) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P02AtanValue.lo))) = N3.frac (34595955814) 1099511627776 := root129_rdn_cert (34595955814 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (46857133690277946130687852544000 : Nat) := by decide +kernel
  have hInt83 : ((34595955820 : Int)-1) * 46857133690277946130687852544000 < (1474352145094009004021927150319 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1474352145094009004021927150319 : Int) * 1099511627776 ≤ (34595955820 : Int) * 46857133690277946130687852544000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P02AtanValue.hi))) = N3.frac (34595955820) 1099511627776 := root129_rup_cert (34595955820 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082P02.g.lo = N3.frac (17297977907) (549755813888) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (34595955814 : Int) * 549755813888 = (17297977907 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P02AtanValue.lo))) = q11EdgeS005G013082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082P02.g.hi = N3.frac (8648988955) (274877906944) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (34595955820 : Int) * 274877906944 = (8648988955 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P02AtanValue.hi))) = q11EdgeS005G013082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082P02.l.lo = N3.frac (144331765263) (1099511627776) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (144331765263 : Int) * 1099511627776 = (144331765263 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.lo) = q11EdgeS005G013082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082P02.l.hi = N3.frac (144331765271) (1099511627776) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (144331765271 : Int) * 1099511627776 = (144331765271 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P02LogValue.hi) = q11EdgeS005G013082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082P02.a.lo = N3.frac (139954614627) (549755813888) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (139954614627 : Int) * 549755813888 = (139954614627 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082P02AtanValue.lo = q11EdgeS005G013082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082P02.a.hi = N3.frac (34988653657) (137438953472) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (34988653657 : Int) * 137438953472 = (34988653657 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082P02AtanValue.hi = q11EdgeS005G013082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082P02_exact : edge (q11EdgeS005G013082X - pinnedEdge 2) q11EdgeS005G013082Y = q11EdgeS005G013082P02 := by
  rw [q11EdgeS005G013082P02U_exact]
  exact q11EdgeS005G013082P02AtU_exact

end Li2Lean.P0.Q11Data
end
