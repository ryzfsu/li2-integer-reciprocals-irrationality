/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G015.Coordinates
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

def q11EdgeS005G015082P07U : Rat := ((-22308539769861637 : Rat) / 48820118232325625)
def q11EdgeS005G015082P07LogArgument : Rat := ((3217647814196917207150188624319769 : Rat) / 2383403944218252907822696031640625)
def q11EdgeS005G015082P07AtanArgument : Rat := ((-22308539769861637 : Rat) / 52153397468750000)
theorem q11EdgeS005G015082P07U_exact : q11EdgeS005G015082X - pinnedEdge 7 = q11EdgeS005G015082P07U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (48820118232325625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 32 - (36 : Int) * 390560945858605000) * (48820118232325625 : Int) = (-22308539769861637 : Int) * 390560945858605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X - pinnedEdge 7) = N3.frac (-22308539769861637) (48820118232325625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082P07U = N3.frac (-22308539769861637) (48820118232325625) := by simp only [q11EdgeS005G015082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (48820118232325625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (48820118232325625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-22308539769861637 : Int) * 48820118232325625 = (-22308539769861637 : Int) * 48820118232325625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X - pinnedEdge 7) = q11EdgeS005G015082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082P07LogArgument_exact : q11EdgeS005G015082P07U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082P07LogArgument := by
  have hBridge1 : q11EdgeS005G015082P07U = N3.frac (-22308539769861637) (48820118232325625) := by simp only [q11EdgeS005G015082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (48820118232325625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (48820118232325625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2383403944218252907822696031640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-22308539769861637 : Int) * (-22308539769861637 : Int) * (2383403944218252907822696031640625 : Int) = (497670946663498299923626124319769 : Int) * 48820118232325625 * 48820118232325625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P07U * q11EdgeS005G015082P07U) = N3.frac (497670946663498299923626124319769) (2383403944218252907822696031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07U ^ 2) = (q11EdgeS005G015082P07U * q11EdgeS005G015082P07U) := pow_two q11EdgeS005G015082P07U
  have hBridge8 : (q11EdgeS005G015082P07U ^ 2) = N3.frac (497670946663498299923626124319769) (2383403944218252907822696031640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83445435950000 : Int) * (83445435950000 : Int) * (6101514097198727444026101841 : Int) = (6963140780885552402500000000 : Int) * 78112189171721 * 78112189171721 := by decide +kernel
  have hBridge14 : (q11EdgeS005G015082Y * q11EdgeS005G015082Y) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G015082Y ^ 2) = (q11EdgeS005G015082Y * q11EdgeS005G015082Y) := pow_two q11EdgeS005G015082Y
  have hBridge16 : (q11EdgeS005G015082Y ^ 2) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := hBridge15.trans hBridge14
  have hInt17 : (2383403944218252907822696031640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2383403944218252907822696031640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((497670946663498299923626124319769 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 2383403944218252907822696031640625) * (2383403944218252907822696031640625 : Int) = (3217647814196917207150188624319769 : Int) * 2383403944218252907822696031640625 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082P07U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (3217647814196917207150188624319769) (2383403944218252907822696031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082P07LogArgument = N3.frac (3217647814196917207150188624319769) (2383403944218252907822696031640625) := by simp only [q11EdgeS005G015082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2383403944218252907822696031640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2383403944218252907822696031640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3217647814196917207150188624319769 : Int) * 2383403944218252907822696031640625 = (3217647814196917207150188624319769 : Int) * 2383403944218252907822696031640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082P07U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082P07AtanArgument_exact : q11EdgeS005G015082P07U / q11EdgeS005G015082Y = q11EdgeS005G015082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G015082P07U = N3.frac (-22308539769861637) (48820118232325625) := by simp only [q11EdgeS005G015082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (48820118232325625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52153397468750000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-22308539769861637 : Int) * 78112189171721 * (52153397468750000 : Int) = (-22308539769861637 : Int) * 48820118232325625 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P07U / q11EdgeS005G015082Y) = N3.frac (-22308539769861637) (52153397468750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082P07AtanArgument = N3.frac (-22308539769861637) (52153397468750000) := by simp only [q11EdgeS005G015082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (52153397468750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (52153397468750000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-22308539769861637 : Int) * 52153397468750000 = (-22308539769861637 : Int) * 52153397468750000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P07U / q11EdgeS005G015082Y) = q11EdgeS005G015082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082P07LogK : Int := 1
def q11EdgeS005G015082P07LogDown : Rat := ((371091227987 : Rat) / 549755813888)
def q11EdgeS005G015082P07LogUp : Rat := ((742182455975 : Rat) / 1099511627776)
def q11EdgeS005G015082P07LogY : Rat := ((-178664585901 : Rat) / 920847041875)
theorem q11EdgeS005G015082P07LogK_exact : logRed q11EdgeS005G015082P07LogArgument = q11EdgeS005G015082P07LogK := by
  have hBridge1 : q11EdgeS005G015082P07LogArgument = N3.frac (3217647814196917207150188624319769) (2383403944218252907822696031640625) := by simp only [q11EdgeS005G015082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2383403944218252907822696031640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1077538088448289322610504156165579 : Int) * 3217647814196917207150188624319769 + (-1454700149934832047160122739391090 : Int) * 2383403944218252907822696031640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082P07LogArgument.num = (3217647814196917207150188624319769 : Int) ∧ q11EdgeS005G015082P07LogArgument.den = (2383403944218252907822696031640625 : Nat) := N3.canonical hInt2 (1077538088448289322610504156165579) (-1454700149934832047160122739391090) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 111 ≤ 3217647814196917207150188624319769 := by decide +kernel
  have hInt6 : (3217647814196917207150188624319769 : Nat) < 2 ^ (111 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3217647814196917207150188624319769 = 111 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 110 ≤ 2383403944218252907822696031640625 := by decide +kernel
  have hInt9 : (2383403944218252907822696031640625 : Nat) < 2 ^ (110 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 2383403944218252907822696031640625 = 110 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2383403944218252907822696031640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4766807888436505815645392063281250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3217647814196917207150188624319769 : Int) * 1 * (4766807888436505815645392063281250 : Int) = (3217647814196917207150188624319769 : Int) * 2383403944218252907822696031640625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P07LogArgument / pow2z (1 : Int)) = N3.frac (3217647814196917207150188624319769) (4766807888436505815645392063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4766807888436505815645392063281250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3217647814196917207150188624319769 : Int) * 3 ≤ (4 : Int) * 4766807888436505815645392063281250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4766807888436505815645392063281250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4766807888436505815645392063281250 ≤ (3217647814196917207150188624319769 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G015082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (111 : Int) - 110 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3217647814196917207150188624319769 : Int) - (Nat.log2 2383403944218252907822696031640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G015082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G015082P07LogDown_exact : rdn (q11EdgeS005G015082P07LogArgument / pow2z q11EdgeS005G015082P07LogK) = q11EdgeS005G015082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P07LogArgument = N3.frac (3217647814196917207150188624319769) (2383403944218252907822696031640625) := by simp only [q11EdgeS005G015082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2383403944218252907822696031640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4766807888436505815645392063281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3217647814196917207150188624319769 : Int) * 1 * (4766807888436505815645392063281250 : Int) = (3217647814196917207150188624319769 : Int) * 2383403944218252907822696031640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P07LogArgument / pow2z q11EdgeS005G015082P07LogK) = N3.frac (3217647814196917207150188624319769) (4766807888436505815645392063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4766807888436505815645392063281250 : Nat) := by decide +kernel
  have hInt17 : (742182455974 : Int) * 4766807888436505815645392063281250 ≤ (3217647814196917207150188624319769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3217647814196917207150188624319769 : Int) * 1099511627776 < ((742182455974 : Int)+1) * 4766807888436505815645392063281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082P07LogArgument / pow2z q11EdgeS005G015082P07LogK)) = N3.frac (742182455974) 1099511627776 := root129_rdn_cert (742182455974 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P07LogDown = N3.frac (371091227987) (549755813888) := by simp only [q11EdgeS005G015082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (742182455974 : Int) * 549755813888 = (371091227987 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082P07LogArgument / pow2z q11EdgeS005G015082P07LogK)) = q11EdgeS005G015082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P07LogUp_exact : rup (q11EdgeS005G015082P07LogArgument / pow2z q11EdgeS005G015082P07LogK) = q11EdgeS005G015082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P07LogArgument = N3.frac (3217647814196917207150188624319769) (2383403944218252907822696031640625) := by simp only [q11EdgeS005G015082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2383403944218252907822696031640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4766807888436505815645392063281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3217647814196917207150188624319769 : Int) * 1 * (4766807888436505815645392063281250 : Int) = (3217647814196917207150188624319769 : Int) * 2383403944218252907822696031640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P07LogArgument / pow2z q11EdgeS005G015082P07LogK) = N3.frac (3217647814196917207150188624319769) (4766807888436505815645392063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4766807888436505815645392063281250 : Nat) := by decide +kernel
  have hInt17 : ((742182455975 : Int)-1) * 4766807888436505815645392063281250 < (3217647814196917207150188624319769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3217647814196917207150188624319769 : Int) * 1099511627776 ≤ (742182455975 : Int) * 4766807888436505815645392063281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082P07LogArgument / pow2z q11EdgeS005G015082P07LogK)) = N3.frac (742182455975) 1099511627776 := root129_rup_cert (742182455975 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P07LogUp = N3.frac (742182455975) (1099511627776) := by simp only [q11EdgeS005G015082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (742182455975 : Int) * 1099511627776 = (742182455975 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082P07LogArgument / pow2z q11EdgeS005G015082P07LogK)) = q11EdgeS005G015082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P07LogY_exact : logCoordinate q11EdgeS005G015082P07LogDown = q11EdgeS005G015082P07LogY := by
  have hBridge1 : q11EdgeS005G015082P07LogDown = N3.frac (371091227987) (549755813888) := by simp only [q11EdgeS005G015082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((371091227987 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-178664585901 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082P07LogDown - (1 : Rat)) = N3.frac (-178664585901) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((371091227987 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (920847041875 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P07LogDown + (1 : Rat)) = N3.frac (920847041875) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-178664585901 : Int) * 549755813888 * (920847041875 : Int) = (-178664585901 : Int) * 549755813888 * (920847041875 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082P07LogDown - (1 : Rat)) / (q11EdgeS005G015082P07LogDown + (1 : Rat))) = N3.frac (-178664585901) (920847041875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082P07LogDown = ((q11EdgeS005G015082P07LogDown - (1 : Rat)) / (q11EdgeS005G015082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082P07LogDown = N3.frac (-178664585901) (920847041875) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-178664585901 : Int) * 920847041875 = (-178664585901 : Int) * 920847041875 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082P07LogDown = q11EdgeS005G015082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082P07LogH0 : Rat := ((34190567390885091516184847295987033182477970597075199494416771501777417962570976045857876542319633528437468935657892491132 : Rat) / 33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125)
def q11EdgeS005G015082P07LogH1 : Rat := ((40733946819072205818454442029930248070249478811506107941171397995406594891877760469217304379086221 : Rat) / 119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375)
def q11EdgeS005G015082P07LogH2 : Rat := ((9649665681122813793871152490913373359607554259504531892792865970316798432 : Rat) / 46947850077901746819206921332667165800710232918737625110924243927001953125)
def q11EdgeS005G015082P07LogH3 : Rat := ((8148096438958316253318874420307504296607649175207 : Rat) / 55365689707123084961446538831962246264190673828125)
def q11EdgeS005G015082P07LogH4 : Rat := ((9614841328125900310508084 : Rat) / 83947968178463862348046875)
def q11EdgeS005G015082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P07LogP1 : Rat := ((31921034255175807981801 : Rat) / 847959274529938003515625)
def q11EdgeS005G015082P07LogP2 : Rat := ((1018952427920107350243775183632974940747203601 : Rat) / 719034931261338765733071932882626574859619140625)
def q11EdgeS005G015082P07LogP3 : Rat := ((32526015356032305100312693234580732391545762934426725679026249665401 : Rat) / 609712338674048659989700277047625529879353674269319806635379791259765625)
def q11EdgeS005G015082P07LogP4 : Rat := ((1038264050364281565109465065983002162685114836254102957883919404757993875579831101347367201 : Rat) / 517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625)
def q11EdgeS005G015082P07LogP5 : Rat := ((33142462317595812175595323356788451913703818375068624713335170060770368859646240713310893481772801974452672309001 : Rat) / 438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625)
def q11EdgeS005G015082P07LogP6 : Rat := ((1057941674940849319113696604718886637150810864658715411973499792971829504477810094064089408706949656773533949946652218109491664456490801 : Rat) / 371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625)
theorem q11EdgeS005G015082P07LogH6_exact : hsum (q11EdgeS005G015082P07LogY ^ 2) 6 0 = q11EdgeS005G015082P07LogH6 := by
  have hBridge1 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge8 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082P07LogH5_exact : hsum (q11EdgeS005G015082P07LogY ^ 2) 5 1 = q11EdgeS005G015082P07LogH5 := by
  have hBridge1 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge8 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31921034255175807981801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 847959274529938003515625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH6)) = q11EdgeS005G015082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 5 0 q11EdgeS005G015082P07LogH6 q11EdgeS005G015082P07LogH5 q11EdgeS005G015082P07LogH6_exact hBridge32
theorem q11EdgeS005G015082P07LogH4_exact : hsum (q11EdgeS005G015082P07LogY ^ 2) 4 2 = q11EdgeS005G015082P07LogH4 := by
  have hBridge1 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge8 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P07LogH4 = N3.frac (9614841328125900310508084) (83947968178463862348046875) := by simp only [q11EdgeS005G015082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9327552019829318038671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31921034255175807981801 : Int) * (1 : Int) * (9327552019829318038671875 : Int) = (31921034255175807981801 : Int) * 847959274529938003515625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH5) = N3.frac (31921034255175807981801) (9327552019829318038671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9327552019829318038671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (83947968178463862348046875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9327552019829318038671875 + (31921034255175807981801 : Int) * 9) * (83947968178463862348046875 : Int) = (9614841328125900310508084 : Int) * 9 * 9327552019829318038671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH5)) = N3.frac (9614841328125900310508084) (83947968178463862348046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83947968178463862348046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (83947968178463862348046875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9614841328125900310508084 : Int) * 83947968178463862348046875 = (9614841328125900310508084 : Int) * 83947968178463862348046875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH5)) = q11EdgeS005G015082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 4 1 q11EdgeS005G015082P07LogH5 q11EdgeS005G015082P07LogH4 q11EdgeS005G015082P07LogH5_exact hBridge32
theorem q11EdgeS005G015082P07LogH3_exact : hsum (q11EdgeS005G015082P07LogY ^ 2) 3 3 = q11EdgeS005G015082P07LogH3 := by
  have hBridge1 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge8 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P07LogH3 = N3.frac (8148096438958316253318874420307504296607649175207) (55365689707123084961446538831962246264190673828125) := by simp only [q11EdgeS005G015082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P07LogH4 = N3.frac (9614841328125900310508084) (83947968178463862348046875) := by simp only [q11EdgeS005G015082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (83947968178463862348046875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7909384243874726423063791261708892323455810546875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31921034255175807981801 : Int) * (9614841328125900310508084 : Int) * (7909384243874726423063791261708892323455810546875 : Int) = (34101742154798547179297594085515996164548375476 : Int) * 847959274529938003515625 * 83947968178463862348046875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH4) = N3.frac (34101742154798547179297594085515996164548375476) (7909384243874726423063791261708892323455810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7909384243874726423063791261708892323455810546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (55365689707123084961446538831962246264190673828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7909384243874726423063791261708892323455810546875 + (34101742154798547179297594085515996164548375476 : Int) * 7) * (55365689707123084961446538831962246264190673828125 : Int) = (8148096438958316253318874420307504296607649175207 : Int) * 7 * 7909384243874726423063791261708892323455810546875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH4)) = N3.frac (8148096438958316253318874420307504296607649175207) (55365689707123084961446538831962246264190673828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55365689707123084961446538831962246264190673828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55365689707123084961446538831962246264190673828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8148096438958316253318874420307504296607649175207 : Int) * 55365689707123084961446538831962246264190673828125 = (8148096438958316253318874420307504296607649175207 : Int) * 55365689707123084961446538831962246264190673828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH4)) = q11EdgeS005G015082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 3 2 q11EdgeS005G015082P07LogH4 q11EdgeS005G015082P07LogH3 q11EdgeS005G015082P07LogH4_exact hBridge32
theorem q11EdgeS005G015082P07LogH2_exact : hsum (q11EdgeS005G015082P07LogY ^ 2) 2 4 = q11EdgeS005G015082P07LogH2 := by
  have hBridge1 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge8 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P07LogH2 = N3.frac (9649665681122813793871152490913373359607554259504531892792865970316798432) (46947850077901746819206921332667165800710232918737625110924243927001953125) := by simp only [q11EdgeS005G015082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P07LogH3 = N3.frac (8148096438958316253318874420307504296607649175207) (55365689707123084961446538831962246264190673828125) := by simp only [q11EdgeS005G015082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (55365689707123084961446538831962246264190673828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46947850077901746819206921332667165800710232918737625110924243927001953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31921034255175807981801 : Int) * (8148096438958316253318874420307504296607649175207 : Int) * (46947850077901746819206921332667165800710232918737625110924243927001953125 : Int) = (260095665542464430029768224379940199465507675757006870608017184916407807 : Int) * 847959274529938003515625 * 55365689707123084961446538831962246264190673828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH3) = N3.frac (260095665542464430029768224379940199465507675757006870608017184916407807) (46947850077901746819206921332667165800710232918737625110924243927001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46947850077901746819206921332667165800710232918737625110924243927001953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46947850077901746819206921332667165800710232918737625110924243927001953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46947850077901746819206921332667165800710232918737625110924243927001953125 + (260095665542464430029768224379940199465507675757006870608017184916407807 : Int) * 5) * (46947850077901746819206921332667165800710232918737625110924243927001953125 : Int) = (9649665681122813793871152490913373359607554259504531892792865970316798432 : Int) * 5 * 46947850077901746819206921332667165800710232918737625110924243927001953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH3)) = N3.frac (9649665681122813793871152490913373359607554259504531892792865970316798432) (46947850077901746819206921332667165800710232918737625110924243927001953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46947850077901746819206921332667165800710232918737625110924243927001953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46947850077901746819206921332667165800710232918737625110924243927001953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9649665681122813793871152490913373359607554259504531892792865970316798432 : Int) * 46947850077901746819206921332667165800710232918737625110924243927001953125 = (9649665681122813793871152490913373359607554259504531892792865970316798432 : Int) * 46947850077901746819206921332667165800710232918737625110924243927001953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH3)) = q11EdgeS005G015082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 2 3 q11EdgeS005G015082P07LogH3 q11EdgeS005G015082P07LogH2 q11EdgeS005G015082P07LogH3_exact hBridge32
theorem q11EdgeS005G015082P07LogH1_exact : hsum (q11EdgeS005G015082P07LogY ^ 2) 1 5 = q11EdgeS005G015082P07LogH1 := by
  have hBridge1 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge8 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P07LogH1 = N3.frac (40733946819072205818454442029930248070249478811506107941171397995406594891877760469217304379086221) (119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375) := by simp only [q11EdgeS005G015082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P07LogH2 = N3.frac (9649665681122813793871152490913373359607554259504531892792865970316798432) (46947850077901746819206921332667165800710232918737625110924243927001953125) := by simp only [q11EdgeS005G015082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46947850077901746819206921332667165800710232918737625110924243927001953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39809864892797858615780641605023768534473183110398441766155383530309420427237637341022491455078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31921034255175807981801 : Int) * (9649665681122813793871152490913373359607554259504531892792865970316798432 : Int) * (39809864892797858615780641605023768534473183110398441766155383530309420427237637341022491455078125 : Int) = (308027308758115734224600141635493178592098567035888725005338155032391488213374376064937641336032 : Int) * 847959274529938003515625 * 46947850077901746819206921332667165800710232918737625110924243927001953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH2) = N3.frac (308027308758115734224600141635493178592098567035888725005338155032391488213374376064937641336032) (39809864892797858615780641605023768534473183110398441766155383530309420427237637341022491455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39809864892797858615780641605023768534473183110398441766155383530309420427237637341022491455078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39809864892797858615780641605023768534473183110398441766155383530309420427237637341022491455078125 + (308027308758115734224600141635493178592098567035888725005338155032391488213374376064937641336032 : Int) * 3) * (119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375 : Int) = (40733946819072205818454442029930248070249478811506107941171397995406594891877760469217304379086221 : Int) * 3 * 39809864892797858615780641605023768534473183110398441766155383530309420427237637341022491455078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH2)) = N3.frac (40733946819072205818454442029930248070249478811506107941171397995406594891877760469217304379086221) (119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40733946819072205818454442029930248070249478811506107941171397995406594891877760469217304379086221 : Int) * 119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375 = (40733946819072205818454442029930248070249478811506107941171397995406594891877760469217304379086221 : Int) * 119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH2)) = q11EdgeS005G015082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 1 4 q11EdgeS005G015082P07LogH2 q11EdgeS005G015082P07LogH1 q11EdgeS005G015082P07LogH2_exact hBridge32
theorem q11EdgeS005G015082P07LogH0_exact : hsum (q11EdgeS005G015082P07LogY ^ 2) 0 6 = q11EdgeS005G015082P07LogH0 := by
  have hBridge1 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge8 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P07LogH0 = N3.frac (34190567390885091516184847295987033182477970597075199494416771501777417962570976045857876542319633528437468935657892491132) (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125) := by simp only [q11EdgeS005G015082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P07LogH1 = N3.frac (40733946819072205818454442029930248070249478811506107941171397995406594891877760469217304379086221) (119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375) := by simp only [q11EdgeS005G015082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31921034255175807981801 : Int) * (40733946819072205818454442029930248070249478811506107941171397995406594891877760469217304379086221 : Int) * (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 : Int) = (433423237253371174076781634464850316255142282029338998490760907057311350304645394575639023666287186402831007648859288007 : Int) * 847959274529938003515625 * 119429594678393575847341924815071305603419549331195325298466150590928261281712912023067474365234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH1) = N3.frac (433423237253371174076781634464850316255142282029338998490760907057311350304645394575639023666287186402831007648859288007) (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 + (433423237253371174076781634464850316255142282029338998490760907057311350304645394575639023666287186402831007648859288007 : Int) * 1) * (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 : Int) = (34190567390885091516184847295987033182477970597075199494416771501777417962570976045857876542319633528437468935657892491132 : Int) * 1 * 33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH1)) = N3.frac (34190567390885091516184847295987033182477970597075199494416771501777417962570976045857876542319633528437468935657892491132) (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34190567390885091516184847295987033182477970597075199494416771501777417962570976045857876542319633528437468935657892491132 : Int) * 33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 = (34190567390885091516184847295987033182477970597075199494416771501777417962570976045857876542319633528437468935657892491132 : Int) * 33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P07LogY ^ 2) * q11EdgeS005G015082P07LogH1)) = q11EdgeS005G015082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 0 5 q11EdgeS005G015082P07LogH1 q11EdgeS005G015082P07LogH0 q11EdgeS005G015082P07LogH1_exact hBridge32
theorem q11EdgeS005G015082P07LogP0_exact : (q11EdgeS005G015082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P07LogP0 := by
  have hBridge1 : q11EdgeS005G015082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082P07LogP1_exact : (q11EdgeS005G015082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P07LogP1 := by
  have hBridge1 : q11EdgeS005G015082P07LogP1 = N3.frac (31921034255175807981801) (847959274529938003515625) := by simp only [q11EdgeS005G015082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge10 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (31921034255175807981801 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 1 * 847959274529938003515625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P07LogP0 * (q11EdgeS005G015082P07LogY ^ 2)) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31921034255175807981801 : Int) * 847959274529938003515625 = (31921034255175807981801 : Int) * 847959274529938003515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P07LogP0 * (q11EdgeS005G015082P07LogY ^ 2)) = q11EdgeS005G015082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 0 q11EdgeS005G015082P07LogP0 q11EdgeS005G015082P07LogP1 q11EdgeS005G015082P07LogP0_exact hBridge19
theorem q11EdgeS005G015082P07LogP2_exact : (q11EdgeS005G015082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P07LogP2 := by
  have hBridge1 : q11EdgeS005G015082P07LogP2 = N3.frac (1018952427920107350243775183632974940747203601) (719034931261338765733071932882626574859619140625) := by simp only [q11EdgeS005G015082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P07LogP1 = N3.frac (31921034255175807981801) (847959274529938003515625) := by simp only [q11EdgeS005G015082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge10 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge9.trans hBridge8
  have hInt11 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (719034931261338765733071932882626574859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31921034255175807981801 : Int) * (31921034255175807981801 : Int) * (719034931261338765733071932882626574859619140625 : Int) = (1018952427920107350243775183632974940747203601 : Int) * 847959274529938003515625 * 847959274529938003515625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P07LogP1 * (q11EdgeS005G015082P07LogY ^ 2)) = N3.frac (1018952427920107350243775183632974940747203601) (719034931261338765733071932882626574859619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (719034931261338765733071932882626574859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (719034931261338765733071932882626574859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1018952427920107350243775183632974940747203601 : Int) * 719034931261338765733071932882626574859619140625 = (1018952427920107350243775183632974940747203601 : Int) * 719034931261338765733071932882626574859619140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P07LogP1 * (q11EdgeS005G015082P07LogY ^ 2)) = q11EdgeS005G015082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 1 q11EdgeS005G015082P07LogP1 q11EdgeS005G015082P07LogP2 q11EdgeS005G015082P07LogP1_exact hBridge19
theorem q11EdgeS005G015082P07LogP3_exact : (q11EdgeS005G015082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P07LogP3 := by
  have hBridge1 : q11EdgeS005G015082P07LogP3 = N3.frac (32526015356032305100312693234580732391545762934426725679026249665401) (609712338674048659989700277047625529879353674269319806635379791259765625) := by simp only [q11EdgeS005G015082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P07LogP2 = N3.frac (1018952427920107350243775183632974940747203601) (719034931261338765733071932882626574859619140625) := by simp only [q11EdgeS005G015082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge10 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge9.trans hBridge8
  have hInt11 : (719034931261338765733071932882626574859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (609712338674048659989700277047625529879353674269319806635379791259765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1018952427920107350243775183632974940747203601 : Int) * (31921034255175807981801 : Int) * (609712338674048659989700277047625529879353674269319806635379791259765625 : Int) = (32526015356032305100312693234580732391545762934426725679026249665401 : Int) * 719034931261338765733071932882626574859619140625 * 847959274529938003515625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P07LogP2 * (q11EdgeS005G015082P07LogY ^ 2)) = N3.frac (32526015356032305100312693234580732391545762934426725679026249665401) (609712338674048659989700277047625529879353674269319806635379791259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (609712338674048659989700277047625529879353674269319806635379791259765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (609712338674048659989700277047625529879353674269319806635379791259765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32526015356032305100312693234580732391545762934426725679026249665401 : Int) * 609712338674048659989700277047625529879353674269319806635379791259765625 = (32526015356032305100312693234580732391545762934426725679026249665401 : Int) * 609712338674048659989700277047625529879353674269319806635379791259765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P07LogP2 * (q11EdgeS005G015082P07LogY ^ 2)) = q11EdgeS005G015082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 2 q11EdgeS005G015082P07LogP2 q11EdgeS005G015082P07LogP3 q11EdgeS005G015082P07LogP2_exact hBridge19
theorem q11EdgeS005G015082P07LogP4_exact : (q11EdgeS005G015082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P07LogP4 := by
  have hBridge1 : q11EdgeS005G015082P07LogP4 = N3.frac (1038264050364281565109465065983002162685114836254102957883919404757993875579831101347367201) (517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625) := by simp only [q11EdgeS005G015082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P07LogP3 = N3.frac (32526015356032305100312693234580732391545762934426725679026249665401) (609712338674048659989700277047625529879353674269319806635379791259765625) := by simp only [q11EdgeS005G015082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge10 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge9.trans hBridge8
  have hInt11 : (609712338674048659989700277047625529879353674269319806635379791259765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32526015356032305100312693234580732391545762934426725679026249665401 : Int) * (31921034255175807981801 : Int) * (517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625 : Int) = (1038264050364281565109465065983002162685114836254102957883919404757993875579831101347367201 : Int) * 609712338674048659989700277047625529879353674269319806635379791259765625 * 847959274529938003515625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P07LogP3 * (q11EdgeS005G015082P07LogY ^ 2)) = N3.frac (1038264050364281565109465065983002162685114836254102957883919404757993875579831101347367201) (517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1038264050364281565109465065983002162685114836254102957883919404757993875579831101347367201 : Int) * 517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625 = (1038264050364281565109465065983002162685114836254102957883919404757993875579831101347367201 : Int) * 517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P07LogP3 * (q11EdgeS005G015082P07LogY ^ 2)) = q11EdgeS005G015082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 3 q11EdgeS005G015082P07LogP3 q11EdgeS005G015082P07LogP4 q11EdgeS005G015082P07LogP3_exact hBridge19
theorem q11EdgeS005G015082P07LogP5_exact : (q11EdgeS005G015082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P07LogP5 := by
  have hBridge1 : q11EdgeS005G015082P07LogP5 = N3.frac (33142462317595812175595323356788451913703818375068624713335170060770368859646240713310893481772801974452672309001) (438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625) := by simp only [q11EdgeS005G015082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P07LogP4 = N3.frac (1038264050364281565109465065983002162685114836254102957883919404757993875579831101347367201) (517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625) := by simp only [q11EdgeS005G015082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge10 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge9.trans hBridge8
  have hInt11 : (517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1038264050364281565109465065983002162685114836254102957883919404757993875579831101347367201 : Int) * (31921034255175807981801 : Int) * (438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625 : Int) = (33142462317595812175595323356788451913703818375068624713335170060770368859646240713310893481772801974452672309001 : Int) * 517011232373998163841307033831477513434716663771408334625394591302719745808281004428863525390625 * 847959274529938003515625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P07LogP4 * (q11EdgeS005G015082P07LogY ^ 2)) = N3.frac (33142462317595812175595323356788451913703818375068624713335170060770368859646240713310893481772801974452672309001) (438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33142462317595812175595323356788451913703818375068624713335170060770368859646240713310893481772801974452672309001 : Int) * 438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625 = (33142462317595812175595323356788451913703818375068624713335170060770368859646240713310893481772801974452672309001 : Int) * 438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P07LogP4 * (q11EdgeS005G015082P07LogY ^ 2)) = q11EdgeS005G015082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 4 q11EdgeS005G015082P07LogP4 q11EdgeS005G015082P07LogP5 q11EdgeS005G015082P07LogP4_exact hBridge19
theorem q11EdgeS005G015082P07LogP6_exact : (q11EdgeS005G015082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P07LogP6 := by
  have hBridge1 : q11EdgeS005G015082P07LogP6 = N3.frac (1057941674940849319113696604718886637150810864658715411973499792971829504477810094064089408706949656773533949946652218109491664456490801) (371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625) := by simp only [q11EdgeS005G015082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P07LogP5 = N3.frac (33142462317595812175595323356788451913703818375068624713335170060770368859646240713310893481772801974452672309001) (438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625) := by simp only [q11EdgeS005G015082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge10 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge9.trans hBridge8
  have hInt11 : (438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33142462317595812175595323356788451913703818375068624713335170060770368859646240713310893481772801974452672309001 : Int) * (31921034255175807981801 : Int) * (371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625 : Int) = (1057941674940849319113696604718886637150810864658715411973499792971829504477810094064089408706949656773533949946652218109491664456490801 : Int) * 438404469527684679767637216383404972288608159935660525921117020710650735224238060406262824917575926519930362701416015625 * 847959274529938003515625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P07LogP5 * (q11EdgeS005G015082P07LogY ^ 2)) = N3.frac (1057941674940849319113696604718886637150810864658715411973499792971829504477810094064089408706949656773533949946652218109491664456490801) (371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1057941674940849319113696604718886637150810864658715411973499792971829504477810094064089408706949656773533949946652218109491664456490801 : Int) * 371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625 = (1057941674940849319113696604718886637150810864658715411973499792971829504477810094064089408706949656773533949946652218109491664456490801 : Int) * 371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P07LogP5 * (q11EdgeS005G015082P07LogY ^ 2)) = q11EdgeS005G015082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07LogY ^ 2) 5 q11EdgeS005G015082P07LogP5 q11EdgeS005G015082P07LogP6 q11EdgeS005G015082P07LogP5_exact hBridge19
def q11EdgeS005G015082P07LogPositive : QI := ⟨((164993212133 : Rat) / 549755813888), ((41248303349 : Rat) / 137438953472)⟩
theorem q11EdgeS005G015082P07LogPositive_exact : logPos q11EdgeS005G015082P07LogArgument q11EdgeS005G015082P07LogK = q11EdgeS005G015082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082P07LogArgument q11EdgeS005G015082P07LogK q11EdgeS005G015082P07LogDown q11EdgeS005G015082P07LogUp q11EdgeS005G015082P07LogY q11EdgeS005G015082P07LogH0 q11EdgeS005G015082P07LogP6 q11EdgeS005G015082P07LogPositive
    q11EdgeS005G015082P07LogDown_exact q11EdgeS005G015082P07LogUp_exact q11EdgeS005G015082P07LogY_exact q11EdgeS005G015082P07LogH0_exact q11EdgeS005G015082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P07LogDown = N3.frac (371091227987) (549755813888) := by simp only [q11EdgeS005G015082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P07LogUp = N3.frac (742182455975) (1099511627776) := by simp only [q11EdgeS005G015082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P07LogY = N3.frac (-178664585901) (920847041875) := by simp only [q11EdgeS005G015082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082P07LogH0 = N3.frac (34190567390885091516184847295987033182477970597075199494416771501777417962570976045857876542319633528437468935657892491132) (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125) := by simp only [q11EdgeS005G015082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P07LogP6 = N3.frac (1057941674940849319113696604718886637150810864658715411973499792971829504477810094064089408706949656773533949946652218109491664456490801) (371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625) := by simp only [q11EdgeS005G015082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (371091227987 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (920847041875 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-178664585901 : Int) * 1 < (0 : Int) * 920847041875 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G015082P07LogY) = N3.frac (178664585901) (920847041875) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-178664585901) (920847041875))
  have hInt18 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-178664585901 : Int) * (34190567390885091516184847295987033182477970597075199494416771501777417962570976045857876542319633528437468935657892491132 : Int) * (31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375 : Int) = (-6108643564612718877613653981508442862612972785781294239426937041874400265755742552554587898732719026340355894961868574930476094729932 : Int) * 920847041875 * 33757144153631720342108065661522182866222828315045860495926010594720106612266330651282237518653346342034637928009033203125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogH0) = N3.frac (-6108643564612718877613653981508442862612972785781294239426937041874400265755742552554587898732719026340355894961868574930476094729932) (31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6108643564612718877613653981508442862612972785781294239426937041874400265755742552554587898732719026340355894961868574930476094729932 : Int) * (31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375 : Int) = (-12217287129225437755227307963016885725225945571562588478853874083748800531511485105109175797465438052680711789923737149860952189459864 : Int) * 1 * 31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogH0)) = N3.frac (-12217287129225437755227307963016885725225945571562588478853874083748800531511485105109175797465438052680711789923737149860952189459864) (31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (342324092141996532343160795904588388097117193668204401098983076328744927625910769931499389636424913923212557724155045562053345520325819961726665496826171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (178664585901 : Int) * (1057941674940849319113696604718886637150810864658715411973499792971829504477810094064089408706949656773533949946652218109491664456490801 : Int) * (342324092141996532343160795904588388097117193668204401098983076328744927625910769931499389636424913923212557724155045562053345520325819961726665496826171875 : Int) = (189016711260717192268686408219449563540312065620621144770851957697021148575901965699278392361267104288297522903583479589795461307730169192280796701 : Int) * 920847041875 * 371749135931377813270516019709821569433726746822107123032650700210237809671098988164406530348582832518655592085821126602240838110446929931640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) = N3.frac (189016711260717192268686408219449563540312065620621144770851957697021148575901965699278392361267104288297522903583479589795461307730169192280796701) (342324092141996532343160795904588388097117193668204401098983076328744927625910769931499389636424913923212557724155045562053345520325819961726665496826171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (920847041875 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-178664585901 : Int) * (-178664585901 : Int) * (847959274529938003515625 : Int) = (31921034255175807981801 : Int) * 920847041875 * 920847041875 := by decide +kernel
  have hBridge37 : (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) = N3.frac (31921034255175807981801) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G015082P07LogY ^ 2) = (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogY) := pow_two q11EdgeS005G015082P07LogY
  have hBridge39 : (q11EdgeS005G015082P07LogY ^ 2) = N3.frac (31921034255175807981801) (847959274529938003515625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 847959274529938003515625 - (31921034255175807981801 : Int) * 1) * (847959274529938003515625 : Int) = (816038240274762195533824 : Int) * 1 * 847959274529938003515625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2)) = N3.frac (816038240274762195533824) (847959274529938003515625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (342324092141996532343160795904588388097117193668204401098983076328744927625910769931499389636424913923212557724155045562053345520325819961726665496826171875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (847959274529938003515625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (329437460201218307022351463536048343331916784520288381731593771244290959556373963525489888765963438526493949694012500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (816038240274762195533824 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (189016711260717192268686408219449563540312065620621144770851957697021148575901965699278392361267104288297522903583479589795461307730169192280796701 : Int) * 847959274529938003515625 * (329437460201218307022351463536048343331916784520288381731593771244290959556373963525489888765963438526493949694012500000000000000000000000000000000000000000 : Int) = (189016711260717192268686408219449563540312065620621144770851957697021148575901965699278392361267104288297522903583479589795461307730169192280796701 : Int) * 342324092141996532343160795904588388097117193668204401098983076328744927625910769931499389636424913923212557724155045562053345520325819961726665496826171875 * (816038240274762195533824 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) / ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2))) = N3.frac (189016711260717192268686408219449563540312065620621144770851957697021148575901965699278392361267104288297522903583479589795461307730169192280796701) (329437460201218307022351463536048343331916784520288381731593771244290959556373963525489888765963438526493949694012500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (329437460201218307022351463536048343331916784520288381731593771244290959556373963525489888765963438526493949694012500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (164718730100609153511175731768024171665958392260144190865796885622145479778186981762744944382981719263246974847006250000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (189016711260717192268686408219449563540312065620621144770851957697021148575901965699278392361267104288297522903583479589795461307730169192280796701 : Int) * (164718730100609153511175731768024171665958392260144190865796885622145479778186981762744944382981719263246974847006250000000000000000000000000000000000000000 : Int) = (189016711260717192268686408219449563540312065620621144770851957697021148575901965699278392361267104288297522903583479589795461307730169192280796701 : Int) * 1 * 329437460201218307022351463536048343331916784520288381731593771244290959556373963525489888765963438526493949694012500000000000000000000000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) / ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2)))) = N3.frac (189016711260717192268686408219449563540312065620621144770851957697021148575901965699278392361267104288297522903583479589795461307730169192280796701) (164718730100609153511175731768024171665958392260144190865796885622145479778186981762744944382981719263246974847006250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G015082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G015082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G015082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G015082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((742182455975 : Int) * 549755813888 - (371091227987 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G015082P07LogUp - q11EdgeS005G015082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (742182455974 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (371091227987 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (742182455974 : Int) = (1 : Int) * 1099511627776 * (371091227987 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082P07LogUp - q11EdgeS005G015082P07LogDown) / q11EdgeS005G015082P07LogDown) = N3.frac (1) (742182455974) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (164718730100609153511175731768024171665958392260144190865796885622145479778186981762744944382981719263246974847006250000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-12217287129225437755227307963016885725225945571562588478853874083748800531511485105109175797465438052680711789923737149860952189459864 : Int) * 164718730100609153511175731768024171665958392260144190865796885622145479778186981762744944382981719263246974847006250000000000000000000000000000000000000000 - (189016711260717192268686408219449563540312065620621144770851957697021148575901965699278392361267104288297522903583479589795461307730169192280796701 : Int) * 31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375) * (2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000 : Int) = (-996977351897320095824880181138975932739569780173856053927993047832061403282707846718679155342635483447600924829170273374305671868256323924322709423894513189 : Int) * 31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375 * 164718730100609153511175731768024171665958392260144190865796885622145479778186981762744944382981719263246974847006250000000000000000000000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) / ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2))))) = N3.frac (-996977351897320095824880181138975932739569780173856053927993047832061403282707846718679155342635483447600924829170273374305671868256323924322709423894513189) (2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G015082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-996977351897320095824880181138975932739569780173856053927993047832061403282707846718679155342635483447600924829170273374305671868256323924322709423894513189 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000) * (2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000 : Int) = (761307227764318106678979517682601851418231073911461662696239718318547574056746086888801709303993975588047162460789988270429743874439662325677290576105486811 : Int) * 2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) / ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2))))) + ((q11EdgeS005G015082P07LogK : Rat) * L2.lo)) = N3.frac (761307227764318106678979517682601851418231073911461662696239718318547574056746086888801709303993975588047162460789988270429743874439662325677290576105486811) (2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (164718730100609153511175731768024171665958392260144190865796885622145479778186981762744944382981719263246974847006250000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-12217287129225437755227307963016885725225945571562588478853874083748800531511485105109175797465438052680711789923737149860952189459864 : Int) * 164718730100609153511175731768024171665958392260144190865796885622145479778186981762744944382981719263246974847006250000000000000000000000000000000000000000 + (189016711260717192268686408219449563540312065620621144770851957697021148575901965699278392361267104288297522903583479589795461307730169192280796701 : Int) * 31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375) * (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 : Int) = (-4984886730378026944973953296317172797902616115661222164064308944449105531072282352904493059024304993602870563748032839719672502512780578231167491508229873991 : Int) * 31085166336019720215197475265990967102054100308505971192637387345017919667490078169893890594783074112632448304793797433376312255859375 * 164718730100609153511175731768024171665958392260144190865796885622145479778186981762744944382981719263246974847006250000000000000000000000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) / ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2))))) = N3.frac (-4984886730378026944973953296317172797902616115661222164064308944449105531072282352904493059024304993602870563748032839719672502512780578231167491508229873991) (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (742182455974 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4984886730378026944973953296317172797902616115661222164064308944449105531072282352904493059024304993602870563748032839719672502512780578231167491508229873991 : Int) * 742182455974 + (1 : Int) * 12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000) * (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 : Int) = (-4984886730360937694055050916139848863381118502255176179392598652366789282159164115015747448765850236240336766432435964719672502512780578231167491508229873991 : Int) * 12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 * 742182455974 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) / ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2))))) + ((q11EdgeS005G015082P07LogUp - q11EdgeS005G015082P07LogDown) / q11EdgeS005G015082P07LogDown)) = N3.frac (-4984886730360937694055050916139848863381118502255176179392598652366789282159164115015747448765850236240336766432435964719672502512780578231167491508229873991) (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G015082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4984886730360937694055050916139848863381118502255176179392598652366789282159164115015747448765850236240336766432435964719672502512780578231167491508229873991 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000) * (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 : Int) = (3806536167947253318476930920185786962228246299517550264946843974590286707234771913214562076410217456533635030734854935887274593263918834268832508491770126009 : Int) * 12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) / ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2))))) + ((q11EdgeS005G015082P07LogUp - q11EdgeS005G015082P07LogDown) / q11EdgeS005G015082P07LogDown)) + ((q11EdgeS005G015082P07LogK : Rat) * L2.hi)) = N3.frac (3806536167947253318476930920185786962228246299517550264946843974590286707234771913214562076410217456533635030734854935887274593263918834268832508491770126009) (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (329986424266 : Int) * 2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000 ≤ (761307227764318106678979517682601851418231073911461662696239718318547574056746086888801709303993975588047162460789988270429743874439662325677290576105486811 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (761307227764318106678979517682601851418231073911461662696239718318547574056746086888801709303993975588047162460789988270429743874439662325677290576105486811 : Int) * 1099511627776 < ((329986424266 : Int)+1) * 2536668443549380964072106269227572243655759240806220539333272038581040388584079519146272143497918476654003412643896250000000000000000000000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) / ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2))))) + ((q11EdgeS005G015082P07LogK : Rat) * L2.lo))) = N3.frac (329986424266) 1099511627776 := root129_rdn_cert (329986424266 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((329986426792 : Int)-1) * 12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 < (3806536167947253318476930920185786962228246299517550264946843974590286707234771913214562076410217456533635030734854935887274593263918834268832508491770126009 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3806536167947253318476930920185786962228246299517550264946843974590286707234771913214562076410217456533635030734854935887274593263918834268832508491770126009 : Int) * 1099511627776 ≤ (329986426792 : Int) * 12683342217746904820360531346137861218278796204031102696666360192905201942920397595731360717489592383270017063219481250000000000000000000000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) / ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2))))) + ((q11EdgeS005G015082P07LogUp - q11EdgeS005G015082P07LogDown) / q11EdgeS005G015082P07LogDown)) + ((q11EdgeS005G015082P07LogK : Rat) * L2.hi))) = N3.frac (329986426792) 1099511627776 := root129_rup_cert (329986426792 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G015082P07LogPositive.lo = N3.frac (164993212133) (549755813888) := by simp only [q11EdgeS005G015082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G015082P07LogPositive.hi = N3.frac (41248303349) (137438953472) := by simp only [q11EdgeS005G015082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (329986424266 : Int) * 549755813888 = (164993212133 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) / ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2))))) + ((q11EdgeS005G015082P07LogK : Rat) * L2.lo))) = q11EdgeS005G015082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (329986426792 : Int) * 137438953472 = (41248303349 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G015082P07LogY * q11EdgeS005G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082P07LogY) * q11EdgeS005G015082P07LogP6) / ((1 : Rat) - (q11EdgeS005G015082P07LogY ^ 2))))) + ((q11EdgeS005G015082P07LogUp - q11EdgeS005G015082P07LogDown) / q11EdgeS005G015082P07LogDown)) + ((q11EdgeS005G015082P07LogK : Rat) * L2.hi))) = q11EdgeS005G015082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G015082P07LogValue : QI := ⟨((164993212133 : Rat) / 549755813888), ((41248303349 : Rat) / 137438953472)⟩
theorem q11EdgeS005G015082P07LogValue_exact : logI q11EdgeS005G015082P07LogArgument = q11EdgeS005G015082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082P07LogArgument q11EdgeS005G015082P07LogK q11EdgeS005G015082P07LogPositive q11EdgeS005G015082P07LogValue q11EdgeS005G015082P07LogK_exact q11EdgeS005G015082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P07LogArgument = N3.frac (3217647814196917207150188624319769) (2383403944218252907822696031640625) := by simp only [q11EdgeS005G015082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2383403944218252907822696031640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2383403944218252907822696031640625 < (3217647814196917207150188624319769 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P07LogPositive.lo = N3.frac (164993212133) (549755813888) := by simp only [q11EdgeS005G015082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082P07LogPositive.hi = N3.frac (41248303349) (137438953472) := by simp only [q11EdgeS005G015082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082P07LogValue.lo = N3.frac (164993212133) (549755813888) := by simp only [q11EdgeS005G015082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082P07LogValue.hi = N3.frac (41248303349) (137438953472) := by simp only [q11EdgeS005G015082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (164993212133 : Int) * 549755813888 = (164993212133 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082P07LogPositive.lo = q11EdgeS005G015082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (41248303349 : Int) * 137438953472 = (41248303349 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082P07LogPositive.hi = q11EdgeS005G015082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082P07AtanMagnitude : Rat := ((22308539769861637 : Rat) / 52153397468750000)
def q11EdgeS005G015082P07AtanReduced : Rat := ((22308539769861637 : Rat) / 52153397468750000)
def q11EdgeS005G015082P07AtanRatio : Rat := ((-7536317929026726 : Rat) / 126615334707361637)
def q11EdgeS005G015082P07AtanDown : Rat := ((-16361109049 : Rat) / 274877906944)
def q11EdgeS005G015082P07AtanUp : Rat := ((-65444436195 : Rat) / 1099511627776)
def q11EdgeS005G015082P07AtanIndex : Nat := 2
theorem q11EdgeS005G015082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082P07AtanArgument = q11EdgeS005G015082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082P07AtanArgument = N3.frac (-22308539769861637) (52153397468750000) := by simp only [q11EdgeS005G015082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (52153397468750000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-22308539769861637 : Int) * 1 < (0 : Int) * 52153397468750000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G015082P07AtanArgument) = N3.frac (22308539769861637) (52153397468750000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-22308539769861637) (52153397468750000))
  have hBridge8 : q11EdgeS005G015082P07AtanMagnitude = N3.frac (22308539769861637) (52153397468750000) := by simp only [q11EdgeS005G015082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (52153397468750000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (52153397468750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22308539769861637 : Int) * 52153397468750000 = (22308539769861637 : Int) * 52153397468750000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G015082P07AtanArgument) = q11EdgeS005G015082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G015082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082P07AtanMagnitude = q11EdgeS005G015082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G015082P07AtanMagnitude = N3.frac (22308539769861637) (52153397468750000) := by simp only [q11EdgeS005G015082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (52153397468750000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (22308539769861637 : Int) * 1 ≤ (1 : Int) * 52153397468750000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P07AtanReduced = N3.frac (22308539769861637) (52153397468750000) := by simp only [q11EdgeS005G015082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (52153397468750000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (52153397468750000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22308539769861637 : Int) * 52153397468750000 = (22308539769861637 : Int) * 52153397468750000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P07AtanMagnitude = q11EdgeS005G015082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P07AtanIndex_exact : atIdx q11EdgeS005G015082P07AtanReduced = q11EdgeS005G015082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G015082P07AtanReduced = N3.frac (22308539769861637) (52153397468750000) := by simp only [q11EdgeS005G015082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (52153397468750000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 52153397468750000 ≤ (22308539769861637 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (52153397468750000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 52153397468750000 ≤ (22308539769861637 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (52153397468750000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (22308539769861637 : Int) * 8 < (5 : Int) * 52153397468750000 := by decide +kernel
  have hBridge37 : q11EdgeS005G015082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G015082P07AtanIndex]
theorem q11EdgeS005G015082P07AtanRatio_exact : (q11EdgeS005G015082P07AtanReduced - (q11EdgeS005G015082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082P07AtanReduced * ((q11EdgeS005G015082P07AtanIndex : Rat) / 4)) = q11EdgeS005G015082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G015082P07AtanReduced = N3.frac (22308539769861637) (52153397468750000) := by simp only [q11EdgeS005G015082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G015082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G015082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G015082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (52153397468750000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (52153397468750000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((22308539769861637 : Int) * 2 - (1 : Int) * 52153397468750000) * (52153397468750000 : Int) = (-3768158964513363 : Int) * 52153397468750000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082P07AtanReduced - ((q11EdgeS005G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3768158964513363) (52153397468750000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (52153397468750000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22308539769861637 : Int) * (1 : Int) * (104306794937500000 : Int) = (22308539769861637 : Int) * 52153397468750000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P07AtanReduced * ((q11EdgeS005G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (22308539769861637) (104306794937500000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 104306794937500000 + (22308539769861637 : Int) * 1) * (104306794937500000 : Int) = (126615334707361637 : Int) * 1 * 104306794937500000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082P07AtanReduced * ((q11EdgeS005G015082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (126615334707361637) (104306794937500000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (52153397468750000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (126615334707361637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (126615334707361637 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-3768158964513363 : Int) * 104306794937500000 * (126615334707361637 : Int) = (-7536317929026726 : Int) * 52153397468750000 * (126615334707361637 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082P07AtanReduced - ((q11EdgeS005G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P07AtanReduced * ((q11EdgeS005G015082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7536317929026726) (126615334707361637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082P07AtanRatio = N3.frac (-7536317929026726) (126615334707361637) := by simp only [q11EdgeS005G015082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (126615334707361637 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (126615334707361637 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-7536317929026726 : Int) * 126615334707361637 = (-7536317929026726 : Int) * 126615334707361637 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082P07AtanReduced - ((q11EdgeS005G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P07AtanReduced * ((q11EdgeS005G015082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082P07AtanDown_exact : rdn q11EdgeS005G015082P07AtanRatio = q11EdgeS005G015082P07AtanDown := by
  have hBridge1 : q11EdgeS005G015082P07AtanRatio = N3.frac (-7536317929026726) (126615334707361637) := by simp only [q11EdgeS005G015082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (126615334707361637 : Nat) := by decide +kernel
  have hInt3 : (-65444436196 : Int) * 126615334707361637 ≤ (-7536317929026726 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-7536317929026726 : Int) * 1099511627776 < ((-65444436196 : Int)+1) * 126615334707361637 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082P07AtanRatio) = N3.frac (-65444436196) 1099511627776 := root129_rdn_cert (-65444436196 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-65444436196 : Int) * 274877906944 = (-16361109049 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082P07AtanRatio) = q11EdgeS005G015082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082P07AtanUp_exact : rup q11EdgeS005G015082P07AtanRatio = q11EdgeS005G015082P07AtanUp := by
  have hBridge1 : q11EdgeS005G015082P07AtanRatio = N3.frac (-7536317929026726) (126615334707361637) := by simp only [q11EdgeS005G015082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (126615334707361637 : Nat) := by decide +kernel
  have hInt3 : ((-65444436195 : Int)-1) * 126615334707361637 < (-7536317929026726 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-7536317929026726 : Int) * 1099511627776 ≤ (-65444436195 : Int) * 126615334707361637 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082P07AtanRatio) = N3.frac (-65444436195) 1099511627776 := root129_rup_cert (-65444436195 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P07AtanUp = N3.frac (-65444436195) (1099511627776) := by simp only [q11EdgeS005G015082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-65444436195 : Int) * 1099511627776 = (-65444436195 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082P07AtanRatio) = q11EdgeS005G015082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082P07AtanH0 : Rat := ((8522941451693008524447892158866147000448235714662107576705417407973857705427764996092078336740850364890040834506530293 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G015082P07AtanH1 : Rat := ((37564606933401063223819374802833260456372483624910374516075701310294573135302450865777565242747 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G015082P07AtanH2 : Rat := ((298177499998252351290619681606299938993525368138774584494264988764480533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G015082P07AtanH3 : Rat := ((563637216029038040729749972900936236539324067295 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G015082P07AtanH4 : Rat := ((828727327981238130450887 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G015082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P07AtanP1 : Rat := ((267685889313269684401 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G015082P07AtanP2 : Rat := ((71655735337436069029400130142702142728801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G015082P07AtanP3 : Rat := ((19181229238197858713480521559319149098716608935086946203133201 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G015082P07AtanP4 : Rat := ((5134544406748684197487906550956043534362290460444908161912509827651092114634897601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G015082P07AtanP5 : Rat := ((1374445085738996234829881904910644755650651952813705908183975487365780336809001004642306373806222022001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G015082P07AtanP6 : Rat := ((367919555088296407324050437824703795254990916126628416084623847693740261610035026088816136823072109305741149851389348506401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G015082P07AtanH6_exact : hsum (-q11EdgeS005G015082P07AtanDown ^ 2) 6 0 = q11EdgeS005G015082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge8 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (-267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082P07AtanH5_exact : hsum (-q11EdgeS005G015082P07AtanDown ^ 2) 5 1 = q11EdgeS005G015082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge8 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (-267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-267685889313269684401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH6)) = q11EdgeS005G015082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P07AtanDown ^ 2) 5 0 q11EdgeS005G015082P07AtanH6 q11EdgeS005G015082P07AtanH5 q11EdgeS005G015082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c5225e18a2488749 : q11EdgeS005G015082P07AtanH4 = N3.frac (828727327981238130450887) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanH4_exact : hsum (-q11EdgeS005G015082P07AtanDown ^ 2) 4 2 = q11EdgeS005G015082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge8 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (-267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P07AtanH4 = N3.frac (828727327981238130450887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c5225e18a2488749
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-267685889313269684401 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-267685889313269684401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH5) = N3.frac (-267685889313269684401) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-267685889313269684401 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828727327981238130450887 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH5)) = N3.frac (828727327981238130450887) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828727327981238130450887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828727327981238130450887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH5)) = q11EdgeS005G015082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P07AtanDown ^ 2) 4 1 q11EdgeS005G015082P07AtanH5 q11EdgeS005G015082P07AtanH4 q11EdgeS005G015082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a7552c5b3eaac986 : q11EdgeS005G015082P07AtanH3 = N3.frac (563637216029038040729749972900936236539324067295) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanH3_exact : hsum (-q11EdgeS005G015082P07AtanDown ^ 2) 3 3 = q11EdgeS005G015082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge8 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (-267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P07AtanH3 = N3.frac (563637216029038040729749972900936236539324067295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a7552c5b3eaac986
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P07AtanH4 = N3.frac (828727327981238130450887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c5225e18a2488749
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-267685889313269684401 : Int) * (828727327981238130450887 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-221838611788867452761610143009119638320513687 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH4) = N3.frac (-221838611788867452761610143009119638320513687) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-221838611788867452761610143009119638320513687 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563637216029038040729749972900936236539324067295 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH4)) = N3.frac (563637216029038040729749972900936236539324067295) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563637216029038040729749972900936236539324067295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563637216029038040729749972900936236539324067295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH4)) = q11EdgeS005G015082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P07AtanDown ^ 2) 3 2 q11EdgeS005G015082P07AtanH4 q11EdgeS005G015082P07AtanH3 q11EdgeS005G015082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af07a483c740177d : q11EdgeS005G015082P07AtanH2 = N3.frac (298177499998252351290619681606299938993525368138774584494264988764480533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanH2_exact : hsum (-q11EdgeS005G015082P07AtanDown ^ 2) 2 4 = q11EdgeS005G015082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge8 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (-267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P07AtanH2 = N3.frac (298177499998252351290619681606299938993525368138774584494264988764480533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_af07a483c740177d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P07AtanH3 = N3.frac (563637216029038040729749972900936236539324067295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a7552c5b3eaac986
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-267685889313269684401 : Int) * (563637216029038040729749972900936236539324067295 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-150877729422788550529636335714745183152657843671056635242368335765295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH3) = N3.frac (-150877729422788550529636335714745183152657843671056635242368335765295) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-150877729422788550529636335714745183152657843671056635242368335765295 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298177499998252351290619681606299938993525368138774584494264988764480533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH3)) = N3.frac (298177499998252351290619681606299938993525368138774584494264988764480533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298177499998252351290619681606299938993525368138774584494264988764480533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298177499998252351290619681606299938993525368138774584494264988764480533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH3)) = q11EdgeS005G015082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P07AtanDown ^ 2) 2 3 q11EdgeS005G015082P07AtanH3 q11EdgeS005G015082P07AtanH2 q11EdgeS005G015082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_16f46f023dd5a135 : q11EdgeS005G015082P07AtanH1 = N3.frac (37564606933401063223819374802833260456372483624910374516075701310294573135302450865777565242747) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanH1_exact : hsum (-q11EdgeS005G015082P07AtanDown ^ 2) 1 5 = q11EdgeS005G015082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge8 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (-267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P07AtanH1 = N3.frac (37564606933401063223819374802833260456372483624910374516075701310294573135302450865777565242747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16f46f023dd5a135
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P07AtanH2 = N3.frac (298177499998252351290619681606299938993525368138774584494264988764480533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_af07a483c740177d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-267685889313269684401 : Int) * (298177499998252351290619681606299938993525368138774584494264988764480533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-79817909260239650421501518972047959858652290036127395680174193774393284324011464491618265733 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH2) = N3.frac (-79817909260239650421501518972047959858652290036127395680174193774393284324011464491618265733) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-79817909260239650421501518972047959858652290036127395680174193774393284324011464491618265733 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37564606933401063223819374802833260456372483624910374516075701310294573135302450865777565242747 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH2)) = N3.frac (37564606933401063223819374802833260456372483624910374516075701310294573135302450865777565242747) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37564606933401063223819374802833260456372483624910374516075701310294573135302450865777565242747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37564606933401063223819374802833260456372483624910374516075701310294573135302450865777565242747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH2)) = q11EdgeS005G015082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P07AtanDown ^ 2) 1 4 q11EdgeS005G015082P07AtanH2 q11EdgeS005G015082P07AtanH1 q11EdgeS005G015082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f9d5bf3f8d9a7089 : q11EdgeS005G015082P07AtanH0 = N3.frac (8522941451693008524447892158866147000448235714662107576705417407973857705427764996092078336740850364890040834506530293) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanH0_exact : hsum (-q11EdgeS005G015082P07AtanDown ^ 2) 0 6 = q11EdgeS005G015082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge8 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (-267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P07AtanH0 = N3.frac (8522941451693008524447892158866147000448235714662107576705417407973857705427764996092078336740850364890040834506530293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f9d5bf3f8d9a7089
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P07AtanH1 = N3.frac (37564606933401063223819374802833260456372483624910374516075701310294573135302450865777565242747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16f46f023dd5a135
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-267685889313269684401 : Int) * (37564606933401063223819374802833260456372483624910374516075701310294573135302450865777565242747 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-10055515213670879961287462821204364214345321098065717322134882383106415712099676942323699082664178572144539644289547 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH1) = N3.frac (-10055515213670879961287462821204364214345321098065717322134882383106415712099676942323699082664178572144539644289547) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-10055515213670879961287462821204364214345321098065717322134882383106415712099676942323699082664178572144539644289547 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8522941451693008524447892158866147000448235714662107576705417407973857705427764996092078336740850364890040834506530293 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH1)) = N3.frac (8522941451693008524447892158866147000448235714662107576705417407973857705427764996092078336740850364890040834506530293) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8522941451693008524447892158866147000448235714662107576705417407973857705427764996092078336740850364890040834506530293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8522941451693008524447892158866147000448235714662107576705417407973857705427764996092078336740850364890040834506530293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P07AtanDown ^ 2)) * q11EdgeS005G015082P07AtanH1)) = q11EdgeS005G015082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P07AtanDown ^ 2) 0 5 q11EdgeS005G015082P07AtanH1 q11EdgeS005G015082P07AtanH0 q11EdgeS005G015082P07AtanH1_exact hBridge33
theorem q11EdgeS005G015082P07AtanP0_exact : (q11EdgeS005G015082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G015082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_39eba053a2249b8c : q11EdgeS005G015082P07AtanP1 = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanP1_exact : (q11EdgeS005G015082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G015082P07AtanP1 = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_39eba053a2249b8c
  have hBridge2 : q11EdgeS005G015082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge10 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (267685889313269684401 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P07AtanP0 * (q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267685889313269684401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (267685889313269684401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P07AtanP0 * (q11EdgeS005G015082P07AtanDown ^ 2)) = q11EdgeS005G015082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07AtanDown ^ 2) 0 q11EdgeS005G015082P07AtanP0 q11EdgeS005G015082P07AtanP1 q11EdgeS005G015082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e5afd1e1a2af9c8b : q11EdgeS005G015082P07AtanP2 = N3.frac (71655735337436069029400130142702142728801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanP2_exact : (q11EdgeS005G015082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G015082P07AtanP2 = N3.frac (71655735337436069029400130142702142728801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e5afd1e1a2af9c8b
  have hBridge2 : q11EdgeS005G015082P07AtanP1 = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_39eba053a2249b8c
  have hBridge3 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge10 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (267685889313269684401 : Int) * (267685889313269684401 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (71655735337436069029400130142702142728801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P07AtanP1 * (q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (71655735337436069029400130142702142728801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71655735337436069029400130142702142728801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (71655735337436069029400130142702142728801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P07AtanP1 * (q11EdgeS005G015082P07AtanDown ^ 2)) = q11EdgeS005G015082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07AtanDown ^ 2) 1 q11EdgeS005G015082P07AtanP1 q11EdgeS005G015082P07AtanP2 q11EdgeS005G015082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aa75ae0930dc0270 : q11EdgeS005G015082P07AtanP3 = N3.frac (19181229238197858713480521559319149098716608935086946203133201) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanP3_exact : (q11EdgeS005G015082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G015082P07AtanP3 = N3.frac (19181229238197858713480521559319149098716608935086946203133201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aa75ae0930dc0270
  have hBridge2 : q11EdgeS005G015082P07AtanP2 = N3.frac (71655735337436069029400130142702142728801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e5afd1e1a2af9c8b
  have hBridge3 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge10 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71655735337436069029400130142702142728801 : Int) * (267685889313269684401 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (19181229238197858713480521559319149098716608935086946203133201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P07AtanP2 * (q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (19181229238197858713480521559319149098716608935086946203133201) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19181229238197858713480521559319149098716608935086946203133201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (19181229238197858713480521559319149098716608935086946203133201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P07AtanP2 * (q11EdgeS005G015082P07AtanDown ^ 2)) = q11EdgeS005G015082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07AtanDown ^ 2) 2 q11EdgeS005G015082P07AtanP2 q11EdgeS005G015082P07AtanP3 q11EdgeS005G015082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_136ea0101a8b8eb6 : q11EdgeS005G015082P07AtanP4 = N3.frac (5134544406748684197487906550956043534362290460444908161912509827651092114634897601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanP4_exact : (q11EdgeS005G015082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G015082P07AtanP4 = N3.frac (5134544406748684197487906550956043534362290460444908161912509827651092114634897601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_136ea0101a8b8eb6
  have hBridge2 : q11EdgeS005G015082P07AtanP3 = N3.frac (19181229238197858713480521559319149098716608935086946203133201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aa75ae0930dc0270
  have hBridge3 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge10 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19181229238197858713480521559319149098716608935086946203133201 : Int) * (267685889313269684401 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5134544406748684197487906550956043534362290460444908161912509827651092114634897601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P07AtanP3 * (q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (5134544406748684197487906550956043534362290460444908161912509827651092114634897601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5134544406748684197487906550956043534362290460444908161912509827651092114634897601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5134544406748684197487906550956043534362290460444908161912509827651092114634897601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P07AtanP3 * (q11EdgeS005G015082P07AtanDown ^ 2)) = q11EdgeS005G015082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07AtanDown ^ 2) 3 q11EdgeS005G015082P07AtanP3 q11EdgeS005G015082P07AtanP4 q11EdgeS005G015082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_46add7461452a78c : q11EdgeS005G015082P07AtanP5 = N3.frac (1374445085738996234829881904910644755650651952813705908183975487365780336809001004642306373806222022001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanP5_exact : (q11EdgeS005G015082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G015082P07AtanP5 = N3.frac (1374445085738996234829881904910644755650651952813705908183975487365780336809001004642306373806222022001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_46add7461452a78c
  have hBridge2 : q11EdgeS005G015082P07AtanP4 = N3.frac (5134544406748684197487906550956043534362290460444908161912509827651092114634897601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_136ea0101a8b8eb6
  have hBridge3 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge10 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5134544406748684197487906550956043534362290460444908161912509827651092114634897601 : Int) * (267685889313269684401 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1374445085738996234829881904910644755650651952813705908183975487365780336809001004642306373806222022001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P07AtanP4 * (q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (1374445085738996234829881904910644755650651952813705908183975487365780336809001004642306373806222022001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1374445085738996234829881904910644755650651952813705908183975487365780336809001004642306373806222022001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1374445085738996234829881904910644755650651952813705908183975487365780336809001004642306373806222022001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P07AtanP4 * (q11EdgeS005G015082P07AtanDown ^ 2)) = q11EdgeS005G015082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07AtanDown ^ 2) 4 q11EdgeS005G015082P07AtanP4 q11EdgeS005G015082P07AtanP5 q11EdgeS005G015082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dd28475c4da28fdf : q11EdgeS005G015082P07AtanP6 = N3.frac (367919555088296407324050437824703795254990916126628416084623847693740261610035026088816136823072109305741149851389348506401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanP6_exact : (q11EdgeS005G015082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G015082P07AtanP6 = N3.frac (367919555088296407324050437824703795254990916126628416084623847693740261610035026088816136823072109305741149851389348506401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dd28475c4da28fdf
  have hBridge2 : q11EdgeS005G015082P07AtanP5 = N3.frac (1374445085738996234829881904910644755650651952813705908183975487365780336809001004642306373806222022001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_46add7461452a78c
  have hBridge3 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16361109049 : Int) * (-16361109049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267685889313269684401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P07AtanDown ^ 2) = (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanDown) := pow_two q11EdgeS005G015082P07AtanDown
  have hBridge10 : (q11EdgeS005G015082P07AtanDown ^ 2) = N3.frac (267685889313269684401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1374445085738996234829881904910644755650651952813705908183975487365780336809001004642306373806222022001 : Int) * (267685889313269684401 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (367919555088296407324050437824703795254990916126628416084623847693740261610035026088816136823072109305741149851389348506401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P07AtanP5 * (q11EdgeS005G015082P07AtanDown ^ 2)) = N3.frac (367919555088296407324050437824703795254990916126628416084623847693740261610035026088816136823072109305741149851389348506401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (367919555088296407324050437824703795254990916126628416084623847693740261610035026088816136823072109305741149851389348506401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (367919555088296407324050437824703795254990916126628416084623847693740261610035026088816136823072109305741149851389348506401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P07AtanP5 * (q11EdgeS005G015082P07AtanDown ^ 2)) = q11EdgeS005G015082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P07AtanDown ^ 2) 5 q11EdgeS005G015082P07AtanP5 q11EdgeS005G015082P07AtanP6 q11EdgeS005G015082P07AtanP5_exact hBridge19
def q11EdgeS005G015082P07AtanSeries : QI := ⟨((-136969940505729101900502765184598422741871517821752044822486073939408750120573460190068446782718642804395888422310836471440890441723665470170957981516961 : Rat) / (45045 * 2 ^ 494)), ((-136969940503633671363371748921851805147066696480374756999437096502175604394812235854818680234370407525756430773239732589319680820029901000704051190070111 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G015082P07AtanShifted : QI := ⟨((88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367 : Rat) / (4295825958251953125 * 2 ^ 494)), ((17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G015082P07AtanPositive : QI := ⟨((88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367 : Rat) / (4295825958251953125 * 2 ^ 494)), ((17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G015082P07AtanValue : QI := ⟨((-3472020489 : Rat) / 8589934592), ((-222209311295 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_97e458e3dafbe768 : q11EdgeS005G015082P07AtanSeries.lo = N3.frac (-136969940505729101900502765184598422741871517821752044822486073939408750120573460190068446782718642804395888422310836471440890441723665470170957981516961) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3119edb376edbbe7 : q11EdgeS005G015082P07AtanSeries.hi = N3.frac (-136969940503633671363371748921851805147066696480374756999437096502175604394812235854818680234370407525756430773239732589319680820029901000704051190070111) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanSeries_exact : atser q11EdgeS005G015082P07AtanRatio = q11EdgeS005G015082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082P07AtanRatio q11EdgeS005G015082P07AtanDown q11EdgeS005G015082P07AtanUp q11EdgeS005G015082P07AtanH0 q11EdgeS005G015082P07AtanP6 q11EdgeS005G015082P07AtanSeries
    q11EdgeS005G015082P07AtanDown_exact q11EdgeS005G015082P07AtanUp_exact q11EdgeS005G015082P07AtanH0_exact q11EdgeS005G015082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P07AtanDown = N3.frac (-16361109049) (274877906944) := by simp only [q11EdgeS005G015082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P07AtanUp = N3.frac (-65444436195) (1099511627776) := by simp only [q11EdgeS005G015082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P07AtanH0 = N3.frac (8522941451693008524447892158866147000448235714662107576705417407973857705427764996092078336740850364890040834506530293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f9d5bf3f8d9a7089
  have hBridge7 : q11EdgeS005G015082P07AtanP6 = N3.frac (367919555088296407324050437824703795254990916126628416084623847693740261610035026088816136823072109305741149851389348506401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dd28475c4da28fdf
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-16361109049 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-16361109049 : Int) * (8522941451693008524447892158866147000448235714662107576705417407973857705427764996092078336740850364890040834506530293 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-139444774509391678139378546129401063268797836407243190250646466360923208059712582293407552512467596072957398987424304226394921357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanH0) = N3.frac (-139444774509391678139378546129401063268797836407243190250646466360923208059712582293407552512467596072957398987424304226394921357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G015082P07AtanDown) = N3.frac (16361109049) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-16361109049) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (16361109049 : Int) * (367919555088296407324050437824703795254990916126628416084623847693740261610035026088816136823072109305741149851389348506401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6019571962059180343863711493626173140291075140252180208262676384263251574883571374548680773873187199541678634485231275070292035522649 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G015082P07AtanDown) * q11EdgeS005G015082P07AtanP6) = N3.frac (6019571962059180343863711493626173140291075140252180208262676384263251574883571374548680773873187199541678634485231275070292035522649) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6019571962059180343863711493626173140291075140252180208262676384263251574883571374548680773873187199541678634485231275070292035522649 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6019571962059180343863711493626173140291075140252180208262676384263251574883571374548680773873187199541678634485231275070292035522649 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G015082P07AtanDown) * q11EdgeS005G015082P07AtanP6) / (13 : Rat)) = N3.frac (6019571962059180343863711493626173140291075140252180208262676384263251574883571374548680773873187199541678634485231275070292035522649) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-139444774509391678139378546129401063268797836407243190250646466360923208059712582293407552512467596072957398987424304226394921357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6019571962059180343863711493626173140291075140252180208262676384263251574883571374548680773873187199541678634485231275070292035522649 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-136969940505729101900502765184598422741871517821752044822486073939408750120573460190068446782718642804395888422310836471440890441723665470170957981516961 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanH0) - (((-q11EdgeS005G015082P07AtanDown) * q11EdgeS005G015082P07AtanP6) / (13 : Rat))) = N3.frac (-136969940505729101900502765184598422741871517821752044822486073939408750120573460190068446782718642804395888422310836471440890441723665470170957981516961) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-139444774509391678139378546129401063268797836407243190250646466360923208059712582293407552512467596072957398987424304226394921357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6019571962059180343863711493626173140291075140252180208262676384263251574883571374548680773873187199541678634485231275070292035522649 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-136969940505729060184869068114478639766350866992372182605335351991799906860226117245735032839569017182038125481123543647607953459070929233047151809559391 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanH0) + (((-q11EdgeS005G015082P07AtanDown) * q11EdgeS005G015082P07AtanP6) / (13 : Rat))) = N3.frac (-136969940505729060184869068114478639766350866992372182605335351991799906860226117245735032839569017182038125481123543647607953459070929233047151809559391) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-65444436195 : Int) * 274877906944 - (-16361109049 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G015082P07AtanUp - q11EdgeS005G015082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-136969940505729060184869068114478639766350866992372182605335351991799906860226117245735032839569017182038125481123543647607953459070929233047151809559391 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-136969940503633671363371748921851805147066696480374756999437096502175604394812235854818680234370407525756430773239732589319680820029901000704051190070111 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanH0) + (((-q11EdgeS005G015082P07AtanDown) * q11EdgeS005G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P07AtanUp - q11EdgeS005G015082P07AtanDown)) = N3.frac (-136969940503633671363371748921851805147066696480374756999437096502175604394812235854818680234370407525756430773239732589319680820029901000704051190070111) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G015082P07AtanSeries.lo = N3.frac (-136969940505729101900502765184598422741871517821752044822486073939408750120573460190068446782718642804395888422310836471440890441723665470170957981516961) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_97e458e3dafbe768
  have hBridge53 : q11EdgeS005G015082P07AtanSeries.hi = N3.frac (-136969940503633671363371748921851805147066696480374756999437096502175604394812235854818680234370407525756430773239732589319680820029901000704051190070111) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3119edb376edbbe7
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-136969940505729101900502765184598422741871517821752044822486073939408750120573460190068446782718642804395888422310836471440890441723665470170957981516961 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-136969940505729101900502765184598422741871517821752044822486073939408750120573460190068446782718642804395888422310836471440890441723665470170957981516961 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanH0) - (((-q11EdgeS005G015082P07AtanDown) * q11EdgeS005G015082P07AtanP6) / (13 : Rat))) = q11EdgeS005G015082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-136969940503633671363371748921851805147066696480374756999437096502175604394812235854818680234370407525756430773239732589319680820029901000704051190070111 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-136969940503633671363371748921851805147066696480374756999437096502175604394812235854818680234370407525756430773239732589319680820029901000704051190070111 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G015082P07AtanDown * q11EdgeS005G015082P07AtanH0) + (((-q11EdgeS005G015082P07AtanDown) * q11EdgeS005G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P07AtanUp - q11EdgeS005G015082P07AtanDown)) = q11EdgeS005G015082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bccf0cd8d0fc15ee : q11EdgeS005G015082P07AtanShifted.lo = N3.frac (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a29fad70471aad2 : q11EdgeS005G015082P07AtanShifted.hi = N3.frac (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanShifted_exact : atanS q11EdgeS005G015082P07AtanReduced = q11EdgeS005G015082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082P07AtanReduced q11EdgeS005G015082P07AtanRatio q11EdgeS005G015082P07AtanIndex q11EdgeS005G015082P07AtanSeries q11EdgeS005G015082P07AtanShifted
    q11EdgeS005G015082P07AtanIndex_exact q11EdgeS005G015082P07AtanRatio_exact q11EdgeS005G015082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P07AtanSeries.lo = N3.frac (-136969940505729101900502765184598422741871517821752044822486073939408750120573460190068446782718642804395888422310836471440890441723665470170957981516961) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_97e458e3dafbe768
  have hBridge9 : q11EdgeS005G015082P07AtanSeries.hi = N3.frac (-136969940503633671363371748921851805147066696480374756999437096502175604394812235854818680234370407525756430773239732589319680820029901000704051190070111) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3119edb376edbbe7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-136969940505729101900502765184598422741871517821752044822486073939408750120573460190068446782718642804395888422310836471440890441723665470170957981516961 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G015082P07AtanSeries.lo) = N3.frac (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-136969940503633671363371748921851805147066696480374756999437096502175604394812235854818680234370407525756430773239732589319680820029901000704051190070111 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G015082P07AtanSeries.hi) = N3.frac (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082P07AtanShifted.lo = N3.frac (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bccf0cd8d0fc15ee
  have hBridge21 : q11EdgeS005G015082P07AtanShifted.hi = N3.frac (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3a29fad70471aad2
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G015082P07AtanSeries.lo) = q11EdgeS005G015082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G015082P07AtanSeries.hi) = q11EdgeS005G015082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c2658cd8eef9777a : q11EdgeS005G015082P07AtanPositive.lo = N3.frac (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a73de5c7c021d3bc : q11EdgeS005G015082P07AtanPositive.hi = N3.frac (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P07AtanPositive_exact : atanP q11EdgeS005G015082P07AtanMagnitude = q11EdgeS005G015082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082P07AtanMagnitude q11EdgeS005G015082P07AtanReduced q11EdgeS005G015082P07AtanShifted q11EdgeS005G015082P07AtanPositive
    q11EdgeS005G015082P07AtanReduced_exact q11EdgeS005G015082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P07AtanMagnitude = N3.frac (22308539769861637) (52153397468750000) := by simp only [q11EdgeS005G015082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (52153397468750000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (22308539769861637 : Int) * 1 ≤ (1 : Int) * 52153397468750000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P07AtanShifted.lo = N3.frac (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bccf0cd8d0fc15ee
  have hBridge10 : q11EdgeS005G015082P07AtanShifted.hi = N3.frac (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3a29fad70471aad2
  have hBridge11 : q11EdgeS005G015082P07AtanPositive.lo = N3.frac (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c2658cd8eef9777a
  have hBridge12 : q11EdgeS005G015082P07AtanPositive.hi = N3.frac (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a73de5c7c021d3bc
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G015082P07AtanShifted.lo = q11EdgeS005G015082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G015082P07AtanShifted.hi = q11EdgeS005G015082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G015082P07AtanValue_exact : atanI q11EdgeS005G015082P07AtanArgument = q11EdgeS005G015082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082P07AtanArgument q11EdgeS005G015082P07AtanMagnitude q11EdgeS005G015082P07AtanPositive q11EdgeS005G015082P07AtanValue
    q11EdgeS005G015082P07AtanMagnitude_exact q11EdgeS005G015082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P07AtanArgument = N3.frac (-22308539769861637) (52153397468750000) := by simp only [q11EdgeS005G015082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (52153397468750000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-22308539769861637 : Int) * 1 < (0 : Int) * 52153397468750000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P07AtanPositive.lo = N3.frac (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c2658cd8eef9777a
  have hBridge10 : q11EdgeS005G015082P07AtanPositive.hi = N3.frac (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a73de5c7c021d3bc
  have hBridge11 : (-q11EdgeS005G015082P07AtanPositive.hi) = N3.frac (-17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-444418622592 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (-17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12305522876796804904367106304170649294779336461519272082241568000667990517115362914809451312415896012196156306082997599185916385741080808959319630884043922334438916096 rfl
  have hInt14 : (-17761799122694511061704746829345873977578408813110667056602309825324245368534961070460664548487830793846833612888728881276611268989684059731560198088629608250190318429 : Int) * 1099511627776 < ((-444418622592 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31637965701010654490190408450839718280984914581088110883524283638808531350114744072165295066488790188083344979030677815915788009406900694672505674715956077665561083903 rfl
  have hBridge15 : (rdn (-q11EdgeS005G015082P07AtanPositive.hi)) = N3.frac (-444418622592) 1099511627776 := root129_rdn_cert (-444418622592 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G015082P07AtanPositive.lo) = N3.frac (-88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-444418622590 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 61531988826797861703333401394932225298351458253623115460230626939360630198290944753118609649037014547192723494878554968941242850821559561960343483715061099463817822207 rfl
  have hInt19 : (-88808995613272719479796496384593409373641269837365318831881139294401549901204013629272702814267913247356291855945507705373456321805535821512587764998432112919804184367 : Int) * 1099511627776 ≤ (-444418622590 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 158185454062239435269454172380119612580469796959413799368598631258021979137859590181755122245486416454204782930689822106567279124918347956198783044284938900536182177792 rfl
  have hBridge20 : (rup (-q11EdgeS005G015082P07AtanPositive.lo)) = N3.frac (-444418622590) 1099511627776 := root129_rup_cert (-444418622590 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G015082P07AtanValue.lo = N3.frac (-3472020489) (8589934592) := by simp only [q11EdgeS005G015082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G015082P07AtanValue.hi = N3.frac (-222209311295) (549755813888) := by simp only [q11EdgeS005G015082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-444418622592 : Int) * 8589934592 = (-3472020489 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G015082P07AtanPositive.hi)) = q11EdgeS005G015082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-444418622590 : Int) * 549755813888 = (-222209311295 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G015082P07AtanPositive.lo)) = q11EdgeS005G015082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G015082P07 : EV := ⟨⟨((-47730319755 : Rat) / 1099511627776), ((-47730319175 : Rat) / 1099511627776)⟩, ⟨((164993212133 : Rat) / 1099511627776), ((41248303349 : Rat) / 274877906944)⟩, ⟨((-3472020489 : Rat) / 8589934592), ((-222209311295 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G015082P07AtU_exact : edge q11EdgeS005G015082P07U q11EdgeS005G015082Y = q11EdgeS005G015082P07 := by
  refine q11Edge082_exact q11EdgeS005G015082P07U q11EdgeS005G015082Y q11EdgeS005G015082P07LogArgument q11EdgeS005G015082P07AtanArgument q11EdgeS005G015082P07LogValue q11EdgeS005G015082P07AtanValue q11EdgeS005G015082P07
    q11EdgeS005G015082P07LogArgument_exact q11EdgeS005G015082P07AtanArgument_exact q11EdgeS005G015082P07LogValue_exact q11EdgeS005G015082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P07U = N3.frac (-22308539769861637) (48820118232325625) := by simp only [q11EdgeS005G015082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (48820118232325625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-22308539769861637 : Int) * 1 < (0 : Int) * 48820118232325625 := by decide +kernel
  have hBridge19 : q11EdgeS005G015082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082P07LogValue.lo = N3.frac (164993212133) (549755813888) := by simp only [q11EdgeS005G015082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082P07LogValue.hi = N3.frac (41248303349) (137438953472) := by simp only [q11EdgeS005G015082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (164993212133 : Int) * (1099511627776 : Int) = (164993212133 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.lo) = N3.frac (164993212133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (41248303349 : Int) * (274877906944 : Int) = (41248303349 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.hi) = N3.frac (41248303349) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082P07AtanValue.lo = N3.frac (-3472020489) (8589934592) := by simp only [q11EdgeS005G015082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082P07AtanValue.hi = N3.frac (-222209311295) (549755813888) := by simp only [q11EdgeS005G015082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((41248303349 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-233629603595 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.hi) - (1 : Rat)) = N3.frac (-233629603595) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (48820118232325625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2683914383292056184291328000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-22308539769861637 : Int) * (-233629603595 : Int) * (2683914383292056184291328000 : Int) = (1042387060643213356061557003 : Int) * 48820118232325625 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.hi) - (1 : Rat))) = N3.frac (1042387060643213356061557003) (2683914383292056184291328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (41936162238938377879552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (-3472020489 : Int) * (41936162238938377879552 : Int) = (-18107766458246073721875 : Int) * 78112189171721 * 8589934592 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082P07AtanValue.lo) = N3.frac (-18107766458246073721875) (41936162238938377879552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2683914383292056184291328000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (41936162238938377879552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2683914383292056184291328000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1042387060643213356061557003 : Int) * 41936162238938377879552 + (-18107766458246073721875 : Int) * 2683914383292056184291328000) * (2683914383292056184291328000 : Int) = (-116509992684535362138442997 : Int) * 2683914383292056184291328000 * 41936162238938377879552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P07AtanValue.lo)) = N3.frac (-116509992684535362138442997) (2683914383292056184291328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((164993212133 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-934518415643 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.lo) - (1 : Rat)) = N3.frac (-934518415643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (48820118232325625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (53678287665841123685826560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-22308539769861637 : Int) * (-934518415643 : Int) * (53678287665841123685826560000 : Int) = (20847741241039952850566387591 : Int) * 48820118232325625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.lo) - (1 : Rat))) = N3.frac (20847741241039952850566387591) (53678287665841123685826560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (-222209311295 : Int) * (2683914383292056184291328 : Int) = (-1158897053322533378453125 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082P07AtanValue.hi) = N3.frac (-1158897053322533378453125) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (53678287665841123685826560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (53678287665841123685826560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((20847741241039952850566387591 : Int) * 2683914383292056184291328 + (-1158897053322533378453125 : Int) * 53678287665841123685826560000) * (53678287665841123685826560000 : Int) = (-2330199825410714718496112409 : Int) * 53678287665841123685826560000 * 2683914383292056184291328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P07AtanValue.hi)) = N3.frac (-2330199825410714718496112409) (53678287665841123685826560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2683914383292056184291328000 : Nat) := by decide +kernel
  have hInt79 : (-47730319755 : Int) * 2683914383292056184291328000 ≤ (-116509992684535362138442997 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-116509992684535362138442997 : Int) * 1099511627776 < ((-47730319755 : Int)+1) * 2683914383292056184291328000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P07AtanValue.lo))) = N3.frac (-47730319755) 1099511627776 := root129_rdn_cert (-47730319755 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (53678287665841123685826560000 : Nat) := by decide +kernel
  have hInt83 : ((-47730319175 : Int)-1) * 53678287665841123685826560000 < (-2330199825410714718496112409 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2330199825410714718496112409 : Int) * 1099511627776 ≤ (-47730319175 : Int) * 53678287665841123685826560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P07AtanValue.hi))) = N3.frac (-47730319175) 1099511627776 := root129_rup_cert (-47730319175 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082P07.g.lo = N3.frac (-47730319755) (1099511627776) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-47730319755 : Int) * 1099511627776 = (-47730319755 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P07AtanValue.lo))) = q11EdgeS005G015082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082P07.g.hi = N3.frac (-47730319175) (1099511627776) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-47730319175 : Int) * 1099511627776 = (-47730319175 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P07AtanValue.hi))) = q11EdgeS005G015082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082P07.l.lo = N3.frac (164993212133) (1099511627776) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (164993212133 : Int) * 1099511627776 = (164993212133 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.lo) = q11EdgeS005G015082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082P07.l.hi = N3.frac (41248303349) (274877906944) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (41248303349 : Int) * 274877906944 = (41248303349 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P07LogValue.hi) = q11EdgeS005G015082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082P07.a.lo = N3.frac (-3472020489) (8589934592) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-3472020489 : Int) * 8589934592 = (-3472020489 : Int) * 8589934592 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082P07AtanValue.lo = q11EdgeS005G015082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082P07.a.hi = N3.frac (-222209311295) (549755813888) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-222209311295 : Int) * 549755813888 = (-222209311295 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082P07AtanValue.hi = q11EdgeS005G015082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082P07_exact : edge (q11EdgeS005G015082X - pinnedEdge 7) q11EdgeS005G015082Y = q11EdgeS005G015082P07 := by
  rw [q11EdgeS005G015082P07U_exact]
  exact q11EdgeS005G015082P07AtU_exact

end Li2Lean.P0.Q11Data
end
