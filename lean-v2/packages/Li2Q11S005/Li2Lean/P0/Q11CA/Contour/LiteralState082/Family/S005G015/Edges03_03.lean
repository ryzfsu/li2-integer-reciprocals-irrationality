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

def q11EdgeS005G015082P03U : Rat := ((4203038692602351 : Rat) / 97640236464651250)
def q11EdgeS005G015082P03LogArgument : Rat := ((10897573004385188108888942610727201 : Rat) / 9533615776873011631290784126562500)
def q11EdgeS005G015082P03AtanArgument : Rat := ((4203038692602351 : Rat) / 104306794937500000)
theorem q11EdgeS005G015082P03U_exact : q11EdgeS005G015082X - pinnedEdge 3 = q11EdgeS005G015082P03U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (97640236464651250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 32 - (20 : Int) * 390560945858605000) * (97640236464651250 : Int) = (4203038692602351 : Int) * 390560945858605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X - pinnedEdge 3) = N3.frac (4203038692602351) (97640236464651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082P03U = N3.frac (4203038692602351) (97640236464651250) := by simp only [q11EdgeS005G015082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (97640236464651250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (97640236464651250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4203038692602351 : Int) * 97640236464651250 = (4203038692602351 : Int) * 97640236464651250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X - pinnedEdge 3) = q11EdgeS005G015082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082P03LogArgument_exact : q11EdgeS005G015082P03U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082P03LogArgument := by
  have hBridge1 : q11EdgeS005G015082P03U = N3.frac (4203038692602351) (97640236464651250) := by simp only [q11EdgeS005G015082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (97640236464651250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (97640236464651250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (9533615776873011631290784126562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4203038692602351 : Int) * (4203038692602351 : Int) * (9533615776873011631290784126562500 : Int) = (17665534251512479982692610727201 : Int) * 97640236464651250 * 97640236464651250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P03U * q11EdgeS005G015082P03U) = N3.frac (17665534251512479982692610727201) (9533615776873011631290784126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03U ^ 2) = (q11EdgeS005G015082P03U * q11EdgeS005G015082P03U) := pow_two q11EdgeS005G015082P03U
  have hBridge8 : (q11EdgeS005G015082P03U ^ 2) = N3.frac (17665534251512479982692610727201) (9533615776873011631290784126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83445435950000 : Int) * (83445435950000 : Int) * (6101514097198727444026101841 : Int) = (6963140780885552402500000000 : Int) * 78112189171721 * 78112189171721 := by decide +kernel
  have hBridge14 : (q11EdgeS005G015082Y * q11EdgeS005G015082Y) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G015082Y ^ 2) = (q11EdgeS005G015082Y * q11EdgeS005G015082Y) := pow_two q11EdgeS005G015082Y
  have hBridge16 : (q11EdgeS005G015082Y ^ 2) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := hBridge15.trans hBridge14
  have hInt17 : (9533615776873011631290784126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9533615776873011631290784126562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((17665534251512479982692610727201 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 9533615776873011631290784126562500) * (9533615776873011631290784126562500 : Int) = (10897573004385188108888942610727201 : Int) * 9533615776873011631290784126562500 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082P03U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (10897573004385188108888942610727201) (9533615776873011631290784126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082P03LogArgument = N3.frac (10897573004385188108888942610727201) (9533615776873011631290784126562500) := by simp only [q11EdgeS005G015082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (9533615776873011631290784126562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9533615776873011631290784126562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10897573004385188108888942610727201 : Int) * 9533615776873011631290784126562500 = (10897573004385188108888942610727201 : Int) * 9533615776873011631290784126562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082P03U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082P03AtanArgument_exact : q11EdgeS005G015082P03U / q11EdgeS005G015082Y = q11EdgeS005G015082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G015082P03U = N3.frac (4203038692602351) (97640236464651250) := by simp only [q11EdgeS005G015082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (97640236464651250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4203038692602351 : Int) * 78112189171721 * (104306794937500000 : Int) = (4203038692602351 : Int) * 97640236464651250 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P03U / q11EdgeS005G015082Y) = N3.frac (4203038692602351) (104306794937500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082P03AtanArgument = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4203038692602351 : Int) * 104306794937500000 = (4203038692602351 : Int) * 104306794937500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P03U / q11EdgeS005G015082Y) = q11EdgeS005G015082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082P03LogK : Int := 0
def q11EdgeS005G015082P03LogDown : Rat := ((628408387399 : Rat) / 549755813888)
def q11EdgeS005G015082P03LogUp : Rat := ((1256816774799 : Rat) / 1099511627776)
def q11EdgeS005G015082P03LogY : Rat := ((78652573511 : Rat) / 1178164201287)
theorem q11EdgeS005G015082P03LogK_exact : logRed q11EdgeS005G015082P03LogArgument = q11EdgeS005G015082P03LogK := by
  have hBridge1 : q11EdgeS005G015082P03LogArgument = N3.frac (10897573004385188108888942610727201) (9533615776873011631290784126562500) := by simp only [q11EdgeS005G015082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9533615776873011631290784126562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1454589394114459459246505879862801 : Int) * 10897573004385188108888942610727201 + (-1662694877238483379377719920521740 : Int) * 9533615776873011631290784126562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082P03LogArgument.num = (10897573004385188108888942610727201 : Int) ∧ q11EdgeS005G015082P03LogArgument.den = (9533615776873011631290784126562500 : Nat) := N3.canonical hInt2 (1454589394114459459246505879862801) (-1662694877238483379377719920521740) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 113 ≤ 10897573004385188108888942610727201 := by decide +kernel
  have hInt6 : (10897573004385188108888942610727201 : Nat) < 2 ^ (113 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 10897573004385188108888942610727201 = 113 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 112 ≤ 9533615776873011631290784126562500 := by decide +kernel
  have hInt9 : (9533615776873011631290784126562500 : Nat) < 2 ^ (112 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 9533615776873011631290784126562500 = 112 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (9533615776873011631290784126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19067231553746023262581568253125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10897573004385188108888942610727201 : Int) * 1 * (19067231553746023262581568253125000 : Int) = (10897573004385188108888942610727201 : Int) * 9533615776873011631290784126562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P03LogArgument / pow2z (1 : Int)) = N3.frac (10897573004385188108888942610727201) (19067231553746023262581568253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (19067231553746023262581568253125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (10897573004385188108888942610727201 : Int) * 3 ≤ (4 : Int) * 19067231553746023262581568253125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (19067231553746023262581568253125000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (10897573004385188108888942610727201 : Int) * 3 < (2 : Int) * 19067231553746023262581568253125000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G015082P03LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (113 : Int) - 112 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10897573004385188108888942610727201 : Int) - (Nat.log2 9533615776873011631290784126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G015082P03LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G015082P03LogDown_exact : rdn (q11EdgeS005G015082P03LogArgument / pow2z q11EdgeS005G015082P03LogK) = q11EdgeS005G015082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P03LogArgument = N3.frac (10897573004385188108888942610727201) (9533615776873011631290784126562500) := by simp only [q11EdgeS005G015082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9533615776873011631290784126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9533615776873011631290784126562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10897573004385188108888942610727201 : Int) * 1 * (9533615776873011631290784126562500 : Int) = (10897573004385188108888942610727201 : Int) * 9533615776873011631290784126562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P03LogArgument / pow2z q11EdgeS005G015082P03LogK) = N3.frac (10897573004385188108888942610727201) (9533615776873011631290784126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9533615776873011631290784126562500 : Nat) := by decide +kernel
  have hInt17 : (1256816774798 : Int) * 9533615776873011631290784126562500 ≤ (10897573004385188108888942610727201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10897573004385188108888942610727201 : Int) * 1099511627776 < ((1256816774798 : Int)+1) * 9533615776873011631290784126562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082P03LogArgument / pow2z q11EdgeS005G015082P03LogK)) = N3.frac (1256816774798) 1099511627776 := root129_rdn_cert (1256816774798 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P03LogDown = N3.frac (628408387399) (549755813888) := by simp only [q11EdgeS005G015082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1256816774798 : Int) * 549755813888 = (628408387399 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082P03LogArgument / pow2z q11EdgeS005G015082P03LogK)) = q11EdgeS005G015082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P03LogUp_exact : rup (q11EdgeS005G015082P03LogArgument / pow2z q11EdgeS005G015082P03LogK) = q11EdgeS005G015082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P03LogArgument = N3.frac (10897573004385188108888942610727201) (9533615776873011631290784126562500) := by simp only [q11EdgeS005G015082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9533615776873011631290784126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9533615776873011631290784126562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10897573004385188108888942610727201 : Int) * 1 * (9533615776873011631290784126562500 : Int) = (10897573004385188108888942610727201 : Int) * 9533615776873011631290784126562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P03LogArgument / pow2z q11EdgeS005G015082P03LogK) = N3.frac (10897573004385188108888942610727201) (9533615776873011631290784126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9533615776873011631290784126562500 : Nat) := by decide +kernel
  have hInt17 : ((1256816774799 : Int)-1) * 9533615776873011631290784126562500 < (10897573004385188108888942610727201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10897573004385188108888942610727201 : Int) * 1099511627776 ≤ (1256816774799 : Int) * 9533615776873011631290784126562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082P03LogArgument / pow2z q11EdgeS005G015082P03LogK)) = N3.frac (1256816774799) 1099511627776 := root129_rup_cert (1256816774799 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P03LogUp = N3.frac (1256816774799) (1099511627776) := by simp only [q11EdgeS005G015082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1256816774799 : Int) * 1099511627776 = (1256816774799 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082P03LogArgument / pow2z q11EdgeS005G015082P03LogK)) = q11EdgeS005G015082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P03LogY_exact : logCoordinate q11EdgeS005G015082P03LogDown = q11EdgeS005G015082P03LogY := by
  have hBridge1 : q11EdgeS005G015082P03LogDown = N3.frac (628408387399) (549755813888) := by simp only [q11EdgeS005G015082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((628408387399 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (78652573511 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082P03LogDown - (1 : Rat)) = N3.frac (78652573511) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((628408387399 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1178164201287 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P03LogDown + (1 : Rat)) = N3.frac (1178164201287) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78652573511 : Int) * 549755813888 * (1178164201287 : Int) = (78652573511 : Int) * 549755813888 * (1178164201287 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082P03LogDown - (1 : Rat)) / (q11EdgeS005G015082P03LogDown + (1 : Rat))) = N3.frac (78652573511) (1178164201287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082P03LogDown = ((q11EdgeS005G015082P03LogDown - (1 : Rat)) / (q11EdgeS005G015082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082P03LogDown = N3.frac (78652573511) (1178164201287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (78652573511 : Int) * 1178164201287 = (78652573511 : Int) * 1178164201287 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082P03LogDown = q11EdgeS005G015082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082P03LogH0 : Rat := ((662283787432560363639532215254767067727373301623137465196909056115039076330159359575731141113447430599916272235981428638916 : Rat) / 661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955)
def q11EdgeS005G015082P03LogH1 : Rat := ((159231235271885524384995438290498667122012678737100017629801813631569031537896761423236196389478041 : Rat) / 476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195)
def q11EdgeS005G015082P03LogH2 : Rat := ((68863568028703093041293907203483091132644123530730804896522722371669364256 : Rat) / 343221440518389330602562516646123690483600409339722074966506251242933064155)
def q11EdgeS005G015082P03LogH3 : Rat := ((7089294126639240683674762842104167976636064445085 : Rat) / 49453013412980258027184345380298062268139849046799)
def q11EdgeS005G015082P03LogH4 : Rat := ((567572436407989278030524 : Rat) / 5089593245712193725673353)
def q11EdgeS005G015082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P03LogP1 : Rat := ((6186227319903258867121 : Rat) / 1388070885194234652456369)
def q11EdgeS005G015082P03LogP2 : Rat := ((38269408453517457121641718738230712334828641 : Rat) / 1926740782323906156903286183647976452005448664161)
def q11EdgeS005G015082P03LogP3 : Rat := ((236743260091686417414426105495847834729692804913329638101324012561 : Rat) / 2674452783260176602097889740099665120651431761088743441297451308386491409)
def q11EdgeS005G015082P03LogP4 : Rat := ((1464547623382153409099309042509327566284370157399920396701152888078992198955002833906881 : Rat) / 3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921)
def q11EdgeS005G015082P03LogP5 : Rat := ((9060024519066066223560045641547404441589000439013233790200062027489875234444169582424659244092112858466559601 : Rat) / 5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849)
def q11EdgeS005G015082P03LogP6 : Rat := ((56047371198839882721230413626674244335802976471054344429107403394415220190114486714625924170213023258630113524357721357461685778721 : Rat) / 7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281)
theorem q11EdgeS005G015082P03LogH6_exact : hsum (q11EdgeS005G015082P03LogY ^ 2) 6 0 = q11EdgeS005G015082P03LogH6 := by
  have hBridge1 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge8 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082P03LogH5_exact : hsum (q11EdgeS005G015082P03LogY ^ 2) 5 1 = q11EdgeS005G015082P03LogH5 := by
  have hBridge1 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge8 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6186227319903258867121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1388070885194234652456369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH6)) = q11EdgeS005G015082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 5 0 q11EdgeS005G015082P03LogH6 q11EdgeS005G015082P03LogH5 q11EdgeS005G015082P03LogH6_exact hBridge32
theorem q11EdgeS005G015082P03LogH4_exact : hsum (q11EdgeS005G015082P03LogY ^ 2) 4 2 = q11EdgeS005G015082P03LogH4 := by
  have hBridge1 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge8 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P03LogH4 = N3.frac (567572436407989278030524) (5089593245712193725673353) := by simp only [q11EdgeS005G015082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15268779737136581177020059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6186227319903258867121 : Int) * (1 : Int) * (15268779737136581177020059 : Int) = (6186227319903258867121 : Int) * 1388070885194234652456369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH5) = N3.frac (6186227319903258867121) (15268779737136581177020059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15268779737136581177020059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5089593245712193725673353 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15268779737136581177020059 + (6186227319903258867121 : Int) * 9) * (5089593245712193725673353 : Int) = (567572436407989278030524 : Int) * 9 * 15268779737136581177020059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH5)) = N3.frac (567572436407989278030524) (5089593245712193725673353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5089593245712193725673353 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5089593245712193725673353 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (567572436407989278030524 : Int) * 5089593245712193725673353 = (567572436407989278030524 : Int) * 5089593245712193725673353 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH5)) = q11EdgeS005G015082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 4 1 q11EdgeS005G015082P03LogH5 q11EdgeS005G015082P03LogH4 q11EdgeS005G015082P03LogH5_exact hBridge32
theorem q11EdgeS005G015082P03LogH3_exact : hsum (q11EdgeS005G015082P03LogY ^ 2) 3 3 = q11EdgeS005G015082P03LogH3 := by
  have hBridge1 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge8 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P03LogH3 = N3.frac (7089294126639240683674762842104167976636064445085) (49453013412980258027184345380298062268139849046799) := by simp only [q11EdgeS005G015082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P03LogH4 = N3.frac (567572436407989278030524) (5089593245712193725673353) := by simp only [q11EdgeS005G015082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5089593245712193725673353 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7064716201854322575312049340042580324019978435257 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6186227319903258867121 : Int) * (567572436407989278030524 : Int) * (7064716201854322575312049340042580324019978435257 : Int) = (3511132112131158337530500294512521802298001404 : Int) * 1388070885194234652456369 * 5089593245712193725673353 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH4) = N3.frac (3511132112131158337530500294512521802298001404) (7064716201854322575312049340042580324019978435257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7064716201854322575312049340042580324019978435257 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49453013412980258027184345380298062268139849046799 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7064716201854322575312049340042580324019978435257 + (3511132112131158337530500294512521802298001404 : Int) * 7) * (49453013412980258027184345380298062268139849046799 : Int) = (7089294126639240683674762842104167976636064445085 : Int) * 7 * 7064716201854322575312049340042580324019978435257 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH4)) = N3.frac (7089294126639240683674762842104167976636064445085) (49453013412980258027184345380298062268139849046799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49453013412980258027184345380298062268139849046799 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49453013412980258027184345380298062268139849046799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7089294126639240683674762842104167976636064445085 : Int) * 49453013412980258027184345380298062268139849046799 = (7089294126639240683674762842104167976636064445085 : Int) * 49453013412980258027184345380298062268139849046799 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH4)) = q11EdgeS005G015082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 3 2 q11EdgeS005G015082P03LogH4 q11EdgeS005G015082P03LogH3 q11EdgeS005G015082P03LogH4_exact hBridge32
theorem q11EdgeS005G015082P03LogH2_exact : hsum (q11EdgeS005G015082P03LogY ^ 2) 2 4 = q11EdgeS005G015082P03LogH2 := by
  have hBridge1 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge8 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P03LogH2 = N3.frac (68863568028703093041293907203483091132644123530730804896522722371669364256) (343221440518389330602562516646123690483600409339722074966506251242933064155) := by simp only [q11EdgeS005G015082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P03LogH3 = N3.frac (7089294126639240683674762842104167976636064445085) (49453013412980258027184345380298062268139849046799) := by simp only [q11EdgeS005G015082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49453013412980258027184345380298062268139849046799 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68644288103677866120512503329224738096720081867944414993301250248586612831 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6186227319903258867121 : Int) * (7089294126639240683674762842104167976636064445085 : Int) * (68644288103677866120512503329224738096720081867944414993301250248586612831 : Int) = (43855985005045384156280774851670607184808332557277980644294424616550285 : Int) * 1388070885194234652456369 * 49453013412980258027184345380298062268139849046799 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH3) = N3.frac (43855985005045384156280774851670607184808332557277980644294424616550285) (68644288103677866120512503329224738096720081867944414993301250248586612831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68644288103677866120512503329224738096720081867944414993301250248586612831 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (343221440518389330602562516646123690483600409339722074966506251242933064155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68644288103677866120512503329224738096720081867944414993301250248586612831 + (43855985005045384156280774851670607184808332557277980644294424616550285 : Int) * 5) * (343221440518389330602562516646123690483600409339722074966506251242933064155 : Int) = (68863568028703093041293907203483091132644123530730804896522722371669364256 : Int) * 5 * 68644288103677866120512503329224738096720081867944414993301250248586612831 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH3)) = N3.frac (68863568028703093041293907203483091132644123530730804896522722371669364256) (343221440518389330602562516646123690483600409339722074966506251242933064155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (343221440518389330602562516646123690483600409339722074966506251242933064155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (343221440518389330602562516646123690483600409339722074966506251242933064155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68863568028703093041293907203483091132644123530730804896522722371669364256 : Int) * 343221440518389330602562516646123690483600409339722074966506251242933064155 = (68863568028703093041293907203483091132644123530730804896522722371669364256 : Int) * 343221440518389330602562516646123690483600409339722074966506251242933064155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH3)) = q11EdgeS005G015082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 2 3 q11EdgeS005G015082P03LogH3 q11EdgeS005G015082P03LogH2 q11EdgeS005G015082P03LogH3_exact hBridge32
theorem q11EdgeS005G015082P03LogH1_exact : hsum (q11EdgeS005G015082P03LogY ^ 2) 1 5 = q11EdgeS005G015082P03LogH1 := by
  have hBridge1 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge8 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P03LogH1 = N3.frac (159231235271885524384995438290498667122012678737100017629801813631569031537896761423236196389478041) (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195) := by simp only [q11EdgeS005G015082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P03LogH2 = N3.frac (68863568028703093041293907203483091132644123530730804896522722371669364256) (343221440518389330602562516646123690483600409339722074966506251242933064155) := by simp only [q11EdgeS005G015082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (343221440518389330602562516646123690483600409339722074966506251242933064155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6186227319903258867121 : Int) * (68863568028703093041293907203483091132644123530730804896522722371669364256 : Int) * (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 : Int) = (426005685885179678755367434881785783411947567812368973047353718699923086637498181927456851026976 : Int) * 1388070885194234652456369 * 343221440518389330602562516646123690483600409339722074966506251242933064155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH2) = N3.frac (426005685885179678755367434881785783411947567812368973047353718699923086637498181927456851026976) (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 + (426005685885179678755367434881785783411947567812368973047353718699923086637498181927456851026976 : Int) * 3) * (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 : Int) = (159231235271885524384995438290498667122012678737100017629801813631569031537896761423236196389478041 : Int) * 3 * 476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH2)) = N3.frac (159231235271885524384995438290498667122012678737100017629801813631569031537896761423236196389478041) (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (159231235271885524384995438290498667122012678737100017629801813631569031537896761423236196389478041 : Int) * 476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 = (159231235271885524384995438290498667122012678737100017629801813631569031537896761423236196389478041 : Int) * 476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH2)) = q11EdgeS005G015082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 1 4 q11EdgeS005G015082P03LogH2 q11EdgeS005G015082P03LogH1 q11EdgeS005G015082P03LogH2_exact hBridge32
theorem q11EdgeS005G015082P03LogH0_exact : hsum (q11EdgeS005G015082P03LogY ^ 2) 0 6 = q11EdgeS005G015082P03LogH0 := by
  have hBridge1 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge8 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P03LogH0 = N3.frac (662283787432560363639532215254767067727373301623137465196909056115039076330159359575731141113447430599916272235981428638916) (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955) := by simp only [q11EdgeS005G015082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P03LogH1 = N3.frac (159231235271885524384995438290498667122012678737100017629801813631569031537896761423236196389478041) (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195) := by simp only [q11EdgeS005G015082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6186227319903258867121 : Int) * (159231235271885524384995438290498667122012678737100017629801813631569031537896761423236196389478041 : Int) * (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 : Int) = (985040617820881648773060189220651512524310630430608209574333094960522857482711747626676828596445363741163084798166389961 : Int) * 1388070885194234652456369 * 476415688758001034118720212566850644015802193507862945970263379738607325353777789723926218615353195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH1) = N3.frac (985040617820881648773060189220651512524310630430608209574333094960522857482711747626676828596445363741163084798166389961) (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 + (985040617820881648773060189220651512524310630430608209574333094960522857482711747626676828596445363741163084798166389961 : Int) * 1) * (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 : Int) = (662283787432560363639532215254767067727373301623137465196909056115039076330159359575731141113447430599916272235981428638916 : Int) * 1 * 661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH1)) = N3.frac (662283787432560363639532215254767067727373301623137465196909056115039076330159359575731141113447430599916272235981428638916) (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (662283787432560363639532215254767067727373301623137465196909056115039076330159359575731141113447430599916272235981428638916 : Int) * 661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 = (662283787432560363639532215254767067727373301623137465196909056115039076330159359575731141113447430599916272235981428638916 : Int) * 661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P03LogY ^ 2) * q11EdgeS005G015082P03LogH1)) = q11EdgeS005G015082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 0 5 q11EdgeS005G015082P03LogH1 q11EdgeS005G015082P03LogH0 q11EdgeS005G015082P03LogH1_exact hBridge32
theorem q11EdgeS005G015082P03LogP0_exact : (q11EdgeS005G015082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P03LogP0 := by
  have hBridge1 : q11EdgeS005G015082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082P03LogP1_exact : (q11EdgeS005G015082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P03LogP1 := by
  have hBridge1 : q11EdgeS005G015082P03LogP1 = N3.frac (6186227319903258867121) (1388070885194234652456369) := by simp only [q11EdgeS005G015082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge10 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6186227319903258867121 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1 * 1388070885194234652456369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P03LogP0 * (q11EdgeS005G015082P03LogY ^ 2)) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6186227319903258867121 : Int) * 1388070885194234652456369 = (6186227319903258867121 : Int) * 1388070885194234652456369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P03LogP0 * (q11EdgeS005G015082P03LogY ^ 2)) = q11EdgeS005G015082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 0 q11EdgeS005G015082P03LogP0 q11EdgeS005G015082P03LogP1 q11EdgeS005G015082P03LogP0_exact hBridge19
theorem q11EdgeS005G015082P03LogP2_exact : (q11EdgeS005G015082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P03LogP2 := by
  have hBridge1 : q11EdgeS005G015082P03LogP2 = N3.frac (38269408453517457121641718738230712334828641) (1926740782323906156903286183647976452005448664161) := by simp only [q11EdgeS005G015082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P03LogP1 = N3.frac (6186227319903258867121) (1388070885194234652456369) := by simp only [q11EdgeS005G015082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge10 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge9.trans hBridge8
  have hInt11 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1926740782323906156903286183647976452005448664161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6186227319903258867121 : Int) * (6186227319903258867121 : Int) * (1926740782323906156903286183647976452005448664161 : Int) = (38269408453517457121641718738230712334828641 : Int) * 1388070885194234652456369 * 1388070885194234652456369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P03LogP1 * (q11EdgeS005G015082P03LogY ^ 2)) = N3.frac (38269408453517457121641718738230712334828641) (1926740782323906156903286183647976452005448664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1926740782323906156903286183647976452005448664161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1926740782323906156903286183647976452005448664161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38269408453517457121641718738230712334828641 : Int) * 1926740782323906156903286183647976452005448664161 = (38269408453517457121641718738230712334828641 : Int) * 1926740782323906156903286183647976452005448664161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P03LogP1 * (q11EdgeS005G015082P03LogY ^ 2)) = q11EdgeS005G015082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 1 q11EdgeS005G015082P03LogP1 q11EdgeS005G015082P03LogP2 q11EdgeS005G015082P03LogP1_exact hBridge19
theorem q11EdgeS005G015082P03LogP3_exact : (q11EdgeS005G015082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P03LogP3 := by
  have hBridge1 : q11EdgeS005G015082P03LogP3 = N3.frac (236743260091686417414426105495847834729692804913329638101324012561) (2674452783260176602097889740099665120651431761088743441297451308386491409) := by simp only [q11EdgeS005G015082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P03LogP2 = N3.frac (38269408453517457121641718738230712334828641) (1926740782323906156903286183647976452005448664161) := by simp only [q11EdgeS005G015082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge10 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge9.trans hBridge8
  have hInt11 : (1926740782323906156903286183647976452005448664161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2674452783260176602097889740099665120651431761088743441297451308386491409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38269408453517457121641718738230712334828641 : Int) * (6186227319903258867121 : Int) * (2674452783260176602097889740099665120651431761088743441297451308386491409 : Int) = (236743260091686417414426105495847834729692804913329638101324012561 : Int) * 1926740782323906156903286183647976452005448664161 * 1388070885194234652456369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P03LogP2 * (q11EdgeS005G015082P03LogY ^ 2)) = N3.frac (236743260091686417414426105495847834729692804913329638101324012561) (2674452783260176602097889740099665120651431761088743441297451308386491409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2674452783260176602097889740099665120651431761088743441297451308386491409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2674452783260176602097889740099665120651431761088743441297451308386491409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (236743260091686417414426105495847834729692804913329638101324012561 : Int) * 2674452783260176602097889740099665120651431761088743441297451308386491409 = (236743260091686417414426105495847834729692804913329638101324012561 : Int) * 2674452783260176602097889740099665120651431761088743441297451308386491409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P03LogP2 * (q11EdgeS005G015082P03LogY ^ 2)) = q11EdgeS005G015082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 2 q11EdgeS005G015082P03LogP2 q11EdgeS005G015082P03LogP3 q11EdgeS005G015082P03LogP2_exact hBridge19
theorem q11EdgeS005G015082P03LogP4_exact : (q11EdgeS005G015082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P03LogP4 := by
  have hBridge1 : q11EdgeS005G015082P03LogP4 = N3.frac (1464547623382153409099309042509327566284370157399920396701152888078992198955002833906881) (3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921) := by simp only [q11EdgeS005G015082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P03LogP3 = N3.frac (236743260091686417414426105495847834729692804913329638101324012561) (2674452783260176602097889740099665120651431761088743441297451308386491409) := by simp only [q11EdgeS005G015082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge10 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge9.trans hBridge8
  have hInt11 : (2674452783260176602097889740099665120651431761088743441297451308386491409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (236743260091686417414426105495847834729692804913329638101324012561 : Int) * (6186227319903258867121 : Int) * (3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921 : Int) = (1464547623382153409099309042509327566284370157399920396701152888078992198955002833906881 : Int) * 2674452783260176602097889740099665120651431761088743441297451308386491409 * 1388070885194234652456369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P03LogP3 * (q11EdgeS005G015082P03LogY ^ 2)) = N3.frac (1464547623382153409099309042509327566284370157399920396701152888078992198955002833906881) (3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1464547623382153409099309042509327566284370157399920396701152888078992198955002833906881 : Int) * 3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921 = (1464547623382153409099309042509327566284370157399920396701152888078992198955002833906881 : Int) * 3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P03LogP3 * (q11EdgeS005G015082P03LogY ^ 2)) = q11EdgeS005G015082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 3 q11EdgeS005G015082P03LogP3 q11EdgeS005G015082P03LogP4 q11EdgeS005G015082P03LogP3_exact hBridge19
theorem q11EdgeS005G015082P03LogP5_exact : (q11EdgeS005G015082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P03LogP5 := by
  have hBridge1 : q11EdgeS005G015082P03LogP5 = N3.frac (9060024519066066223560045641547404441589000439013233790200062027489875234444169582424659244092112858466559601) (5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849) := by simp only [q11EdgeS005G015082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P03LogP4 = N3.frac (1464547623382153409099309042509327566284370157399920396701152888078992198955002833906881) (3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921) := by simp only [q11EdgeS005G015082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge10 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge9.trans hBridge8
  have hInt11 : (3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1464547623382153409099309042509327566284370157399920396701152888078992198955002833906881 : Int) * (6186227319903258867121 : Int) * (5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849 : Int) = (9060024519066066223560045641547404441589000439013233790200062027489875234444169582424659244092112858466559601 : Int) * 3712330042270137928197819838183251771551705403957373604963091270690446691068398361485139365833921 * 1388070885194234652456369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P03LogP4 * (q11EdgeS005G015082P03LogY ^ 2)) = N3.frac (9060024519066066223560045641547404441589000439013233790200062027489875234444169582424659244092112858466559601) (5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9060024519066066223560045641547404441589000439013233790200062027489875234444169582424659244092112858466559601 : Int) * 5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849 = (9060024519066066223560045641547404441589000439013233790200062027489875234444169582424659244092112858466559601 : Int) * 5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P03LogP4 * (q11EdgeS005G015082P03LogY ^ 2)) = q11EdgeS005G015082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 4 q11EdgeS005G015082P03LogP4 q11EdgeS005G015082P03LogP5 q11EdgeS005G015082P03LogP4_exact hBridge19
theorem q11EdgeS005G015082P03LogP6_exact : (q11EdgeS005G015082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P03LogP6 := by
  have hBridge1 : q11EdgeS005G015082P03LogP6 = N3.frac (56047371198839882721230413626674244335802976471054344429107403394415220190114486714625924170213023258630113524357721357461685778721) (7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281) := by simp only [q11EdgeS005G015082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P03LogP5 = N3.frac (9060024519066066223560045641547404441589000439013233790200062027489875234444169582424659244092112858466559601) (5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849) := by simp only [q11EdgeS005G015082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge10 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge9.trans hBridge8
  have hInt11 : (5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9060024519066066223560045641547404441589000439013233790200062027489875234444169582424659244092112858466559601 : Int) * (6186227319903258867121 : Int) * (7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281 : Int) = (56047371198839882721230413626674244335802976471054344429107403394415220190114486714625924170213023258630113524357721357461685778721 : Int) * 5152977247907060898629292117393868178297524605137975508992218620935677040046831022037177643778059625216948902476752692849 * 1388070885194234652456369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P03LogP5 * (q11EdgeS005G015082P03LogY ^ 2)) = N3.frac (56047371198839882721230413626674244335802976471054344429107403394415220190114486714625924170213023258630113524357721357461685778721) (7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (56047371198839882721230413626674244335802976471054344429107403394415220190114486714625924170213023258630113524357721357461685778721 : Int) * 7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281 = (56047371198839882721230413626674244335802976471054344429107403394415220190114486714625924170213023258630113524357721357461685778721 : Int) * 7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P03LogP5 * (q11EdgeS005G015082P03LogY ^ 2)) = q11EdgeS005G015082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03LogY ^ 2) 5 q11EdgeS005G015082P03LogP5 q11EdgeS005G015082P03LogP6 q11EdgeS005G015082P03LogP5_exact hBridge19
def q11EdgeS005G015082P03LogPositive : QI := ⟨((147022350289 : Rat) / 1099511627776), ((147022350291 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082P03LogPositive_exact : logPos q11EdgeS005G015082P03LogArgument q11EdgeS005G015082P03LogK = q11EdgeS005G015082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082P03LogArgument q11EdgeS005G015082P03LogK q11EdgeS005G015082P03LogDown q11EdgeS005G015082P03LogUp q11EdgeS005G015082P03LogY q11EdgeS005G015082P03LogH0 q11EdgeS005G015082P03LogP6 q11EdgeS005G015082P03LogPositive
    q11EdgeS005G015082P03LogDown_exact q11EdgeS005G015082P03LogUp_exact q11EdgeS005G015082P03LogY_exact q11EdgeS005G015082P03LogH0_exact q11EdgeS005G015082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P03LogDown = N3.frac (628408387399) (549755813888) := by simp only [q11EdgeS005G015082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P03LogUp = N3.frac (1256816774799) (1099511627776) := by simp only [q11EdgeS005G015082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P03LogY = N3.frac (78652573511) (1178164201287) := by simp only [q11EdgeS005G015082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082P03LogH0 = N3.frac (662283787432560363639532215254767067727373301623137465196909056115039076330159359575731141113447430599916272235981428638916) (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955) := by simp only [q11EdgeS005G015082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P03LogP6 = N3.frac (56047371198839882721230413626674244335802976471054344429107403394415220190114486714625924170213023258630113524357721357461685778721) (7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281) := by simp only [q11EdgeS005G015082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (628408387399 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1178164201287 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1178164201287 ≤ (78652573511 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G015082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (78652573511 : Int) * (662283787432560363639532215254767067727373301623137465196909056115039076330159359575731141113447430599916272235981428638916 : Int) * (779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085 : Int) = (52090324276182951956103199065978242387609144312852595099858093626069735023695399135374875347997338425893985432485617655253141365354076 : Int) * 1178164201287 * 661298746814739481990759155065546416214848990992706856987334723020078553472676647828104464284850985236175109151183262248955 := by decide +kernel
  have hBridge21 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogH0) = N3.frac (52090324276182951956103199065978242387609144312852595099858093626069735023695399135374875347997338425893985432485617655253141365354076) (779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (52090324276182951956103199065978242387609144312852595099858093626069735023695399135374875347997338425893985432485617655253141365354076 : Int) * (779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085 : Int) = (104180648552365903912206398131956484775218288625705190199716187252139470047390798270749750695994676851787970864971235310506282730708152 : Int) * 1 * 779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogH0)) = N3.frac (104180648552365903912206398131956484775218288625705190199716187252139470047390798270749750695994676851787970864971235310506282730708152) (779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8427052360854389437148636930559715714676022441685439233059535374649985245038815080998945186734278447510568494296122936684117490552629652531906118253186596647 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (78652573511 : Int) * (56047371198839882721230413626674244335802976471054344429107403394415220190114486714625924170213023258630113524357721357461685778721 : Int) * (8427052360854389437148636930559715714676022441685439233059535374649985245038815080998945186734278447510568494296122936684117490552629652531906118253186596647 : Int) = (4408269983315058073650193828140932113072118976102205188886283373593574032860231061828148379663991488378957769132820968128209949076836732059431 : Int) * 1178164201287 * 7152697689888105164172061571952595802497675318831561082677029450771503956660616142280279957258553724955154680713298589964032352425001553230805281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) = N3.frac (4408269983315058073650193828140932113072118976102205188886283373593574032860231061828148379663991488378957769132820968128209949076836732059431) (8427052360854389437148636930559715714676022441685439233059535374649985245038815080998945186734278447510568494296122936684117490552629652531906118253186596647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1178164201287 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (78652573511 : Int) * (78652573511 : Int) * (1388070885194234652456369 : Int) = (6186227319903258867121 : Int) * 1178164201287 * 1178164201287 := by decide +kernel
  have hBridge36 : (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) = N3.frac (6186227319903258867121) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G015082P03LogY ^ 2) = (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogY) := pow_two q11EdgeS005G015082P03LogY
  have hBridge38 : (q11EdgeS005G015082P03LogY ^ 2) = N3.frac (6186227319903258867121) (1388070885194234652456369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1388070885194234652456369 - (6186227319903258867121 : Int) * 1) * (1388070885194234652456369 : Int) = (1381884657874331393589248 : Int) * 1 * 1388070885194234652456369 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2)) = N3.frac (1381884657874331393589248) (1388070885194234652456369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8427052360854389437148636930559715714676022441685439233059535374649985245038815080998945186734278447510568494296122936684117490552629652531906118253186596647 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1388070885194234652456369 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8389495444923775543916035370971970312812387071161255603532196651930856558983403366620971030295759768121714773311616278885306406213560927200054420196424679424 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1381884657874331393589248 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4408269983315058073650193828140932113072118976102205188886283373593574032860231061828148379663991488378957769132820968128209949076836732059431 : Int) * 1388070885194234652456369 * (8389495444923775543916035370971970312812387071161255603532196651930856558983403366620971030295759768121714773311616278885306406213560927200054420196424679424 : Int) = (4408269983315058073650193828140932113072118976102205188886283373593574032860231061828148379663991488378957769132820968128209949076836732059431 : Int) * 8427052360854389437148636930559715714676022441685439233059535374649985245038815080998945186734278447510568494296122936684117490552629652531906118253186596647 * (1381884657874331393589248 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) / ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2))) = N3.frac (4408269983315058073650193828140932113072118976102205188886283373593574032860231061828148379663991488378957769132820968128209949076836732059431) (8389495444923775543916035370971970312812387071161255603532196651930856558983403366620971030295759768121714773311616278885306406213560927200054420196424679424) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (8389495444923775543916035370971970312812387071161255603532196651930856558983403366620971030295759768121714773311616278885306406213560927200054420196424679424 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4194747722461887771958017685485985156406193535580627801766098325965428279491701683310485515147879884060857386655808139442653203106780463600027210098212339712 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (4408269983315058073650193828140932113072118976102205188886283373593574032860231061828148379663991488378957769132820968128209949076836732059431 : Int) * (4194747722461887771958017685485985156406193535580627801766098325965428279491701683310485515147879884060857386655808139442653203106780463600027210098212339712 : Int) = (4408269983315058073650193828140932113072118976102205188886283373593574032860231061828148379663991488378957769132820968128209949076836732059431 : Int) * 1 * 8389495444923775543916035370971970312812387071161255603532196651930856558983403366620971030295759768121714773311616278885306406213560927200054420196424679424 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) / ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2)))) = N3.frac (4408269983315058073650193828140932113072118976102205188886283373593574032860231061828148379663991488378957769132820968128209949076836732059431) (4194747722461887771958017685485985156406193535580627801766098325965428279491701683310485515147879884060857386655808139442653203106780463600027210098212339712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G015082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G015082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G015082P03LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G015082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1256816774799 : Int) * 549755813888 - (628408387399 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G015082P03LogUp - q11EdgeS005G015082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1256816774798 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (628408387399 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1256816774798 : Int) = (1 : Int) * 1099511627776 * (628408387399 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G015082P03LogUp - q11EdgeS005G015082P03LogDown) / q11EdgeS005G015082P03LogDown) = N3.frac (1) (1256816774798) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4194747722461887771958017685485985156406193535580627801766098325965428279491701683310485515147879884060857386655808139442653203106780463600027210098212339712 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((104180648552365903912206398131956484775218288625705190199716187252139470047390798270749750695994676851787970864971235310506282730708152 : Int) * 4194747722461887771958017685485985156406193535580627801766098325965428279491701683310485515147879884060857386655808139442653203106780463600027210098212339712 - (4408269983315058073650193828140932113072118976102205188886283373593574032860231061828148379663991488378957769132820968128209949076836732059431 : Int) * 779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085) * (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) = (215948459822866475766110498113489947125197396310664383818601099064559066084223240468142644041993699775423860942260281013010888370744231898761064169538236843609 : Int) * 779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085 * 4194747722461887771958017685485985156406193535580627801766098325965428279491701683310485515147879884060857386655808139442653203106780463600027210098212339712 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) / ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2))))) = N3.frac (215948459822866475766110498113489947125197396310664383818601099064559066084223240468142644041993699775423860942260281013010888370744231898761064169538236843609) (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G015082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((215948459822866475766110498113489947125197396310664383818601099064559066084223240468142644041993699775423860942260281013010888370744231898761064169538236843609 : Int) * 1 + (0 : Int) * 1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120) * (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) = (215948459822866475766110498113489947125197396310664383818601099064559066084223240468142644041993699775423860942260281013010888370744231898761064169538236843609 : Int) * 1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) / ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2))))) + ((q11EdgeS005G015082P03LogK : Rat) * L2.lo)) = N3.frac (215948459822866475766110498113489947125197396310664383818601099064559066084223240468142644041993699775423860942260281013010888370744231898761064169538236843609) (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4194747722461887771958017685485985156406193535580627801766098325965428279491701683310485515147879884060857386655808139442653203106780463600027210098212339712 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((104180648552365903912206398131956484775218288625705190199716187252139470047390798270749750695994676851787970864971235310506282730708152 : Int) * 4194747722461887771958017685485985156406193535580627801766098325965428279491701683310485515147879884060857386655808139442653203106780463600027210098212339712 + (4408269983315058073650193828140932113072118976102205188886283373593574032860231061828148379663991488378957769132820968128209949076836732059431 : Int) * 779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085) * (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) = (215948459822869870133997650708206657774445064828391449350212697762554508522420907520147946419911307449676202215706332810493120642889690620421853333821922605479 : Int) * 779118509853081577158626880642582473591992827262240331404611349021872221416134402966415279435360478674593276531973872698503126925405085 * 4194747722461887771958017685485985156406193535580627801766098325965428279491701683310485515147879884060857386655808139442653203106780463600027210098212339712 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) / ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2))))) = N3.frac (215948459822869870133997650708206657774445064828391449350212697762554508522420907520147946419911307449676202215706332810493120642889690620421853333821922605479) (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1256816774798 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((215948459822869870133997650708206657774445064828391449350212697762554508522420907520147946419911307449676202215706332810493120642889690620421853333821922605479 : Int) * 1256816774798 + (1 : Int) * 1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120) * (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) = (215948459824154844925496110537473756548189597508990640200986931147159311397674430507542442957824103230103558862827593693234744482211241288568420452526729066919 : Int) * 1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 * 1256816774798 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) / ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2))))) + ((q11EdgeS005G015082P03LogUp - q11EdgeS005G015082P03LogDown) / q11EdgeS005G015082P03LogDown)) = N3.frac (215948459824154844925496110537473756548189597508990640200986931147159311397674430507542442957824103230103558862827593693234744482211241288568420452526729066919) (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G015082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((215948459824154844925496110537473756548189597508990640200986931147159311397674430507542442957824103230103558862827593693234744482211241288568420452526729066919 : Int) * 1 + (0 : Int) * 1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120) * (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Int) = (215948459824154844925496110537473756548189597508990640200986931147159311397674430507542442957824103230103558862827593693234744482211241288568420452526729066919 : Int) * 1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) / ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2))))) + ((q11EdgeS005G015082P03LogUp - q11EdgeS005G015082P03LogDown) / q11EdgeS005G015082P03LogDown)) + ((q11EdgeS005G015082P03LogK : Rat) * L2.hi)) = N3.frac (215948459824154844925496110537473756548189597508990640200986931147159311397674430507542442957824103230103558862827593693234744482211241288568420452526729066919) (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Nat) := by decide +kernel
  have hInt113 : (147022350289 : Int) * 1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 ≤ (215948459822866475766110498113489947125197396310664383818601099064559066084223240468142644041993699775423860942260281013010888370744231898761064169538236843609 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (215948459822866475766110498113489947125197396310664383818601099064559066084223240468142644041993699775423860942260281013010888370744231898761064169538236843609 : Int) * 1099511627776 < ((147022350289 : Int)+1) * 1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) / ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2))))) + ((q11EdgeS005G015082P03LogK : Rat) * L2.lo))) = N3.frac (147022350289) 1099511627776 := root129_rdn_cert (147022350289 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 : Nat) := by decide +kernel
  have hInt117 : ((147022350291 : Int)-1) * 1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 < (215948459824154844925496110537473756548189597508990640200986931147159311397674430507542442957824103230103558862827593693234744482211241288568420452526729066919 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (215948459824154844925496110537473756548189597508990640200986931147159311397674430507542442957824103230103558862827593693234744482211241288568420452526729066919 : Int) * 1099511627776 ≤ (147022350291 : Int) * 1614977873147826792203836808912104285216384511198541703679947855496689887604305148074536923331933755363430093862486133685421483196110478486010475887811750789120 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) / ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2))))) + ((q11EdgeS005G015082P03LogUp - q11EdgeS005G015082P03LogDown) / q11EdgeS005G015082P03LogDown)) + ((q11EdgeS005G015082P03LogK : Rat) * L2.hi))) = N3.frac (147022350291) 1099511627776 := root129_rup_cert (147022350291 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G015082P03LogPositive.lo = N3.frac (147022350289) (1099511627776) := by simp only [q11EdgeS005G015082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G015082P03LogPositive.hi = N3.frac (147022350291) (1099511627776) := by simp only [q11EdgeS005G015082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (147022350289 : Int) * 1099511627776 = (147022350289 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) / ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2))))) + ((q11EdgeS005G015082P03LogK : Rat) * L2.lo))) = q11EdgeS005G015082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (147022350291 : Int) * 1099511627776 = (147022350291 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P03LogY * q11EdgeS005G015082P03LogP6) / ((1 : Rat) - (q11EdgeS005G015082P03LogY ^ 2))))) + ((q11EdgeS005G015082P03LogUp - q11EdgeS005G015082P03LogDown) / q11EdgeS005G015082P03LogDown)) + ((q11EdgeS005G015082P03LogK : Rat) * L2.hi))) = q11EdgeS005G015082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G015082P03LogValue : QI := ⟨((147022350289 : Rat) / 1099511627776), ((147022350291 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082P03LogValue_exact : logI q11EdgeS005G015082P03LogArgument = q11EdgeS005G015082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082P03LogArgument q11EdgeS005G015082P03LogK q11EdgeS005G015082P03LogPositive q11EdgeS005G015082P03LogValue q11EdgeS005G015082P03LogK_exact q11EdgeS005G015082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P03LogArgument = N3.frac (10897573004385188108888942610727201) (9533615776873011631290784126562500) := by simp only [q11EdgeS005G015082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9533615776873011631290784126562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9533615776873011631290784126562500 < (10897573004385188108888942610727201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P03LogPositive.lo = N3.frac (147022350289) (1099511627776) := by simp only [q11EdgeS005G015082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082P03LogPositive.hi = N3.frac (147022350291) (1099511627776) := by simp only [q11EdgeS005G015082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082P03LogValue.lo = N3.frac (147022350289) (1099511627776) := by simp only [q11EdgeS005G015082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082P03LogValue.hi = N3.frac (147022350291) (1099511627776) := by simp only [q11EdgeS005G015082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (147022350289 : Int) * 1099511627776 = (147022350289 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082P03LogPositive.lo = q11EdgeS005G015082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (147022350291 : Int) * 1099511627776 = (147022350291 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082P03LogPositive.hi = q11EdgeS005G015082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082P03AtanMagnitude : Rat := ((4203038692602351 : Rat) / 104306794937500000)
def q11EdgeS005G015082P03AtanReduced : Rat := ((4203038692602351 : Rat) / 104306794937500000)
def q11EdgeS005G015082P03AtanRatio : Rat := ((4203038692602351 : Rat) / 104306794937500000)
def q11EdgeS005G015082P03AtanDown : Rat := ((22152391497 : Rat) / 549755813888)
def q11EdgeS005G015082P03AtanUp : Rat := ((44304782995 : Rat) / 1099511627776)
def q11EdgeS005G015082P03AtanIndex : Nat := 0
theorem q11EdgeS005G015082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082P03AtanArgument = q11EdgeS005G015082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082P03AtanArgument = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (104306794937500000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 104306794937500000 ≤ (4203038692602351 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G015082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P03AtanMagnitude = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4203038692602351 : Int) * 104306794937500000 = (4203038692602351 : Int) * 104306794937500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P03AtanArgument = q11EdgeS005G015082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082P03AtanMagnitude = q11EdgeS005G015082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G015082P03AtanMagnitude = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (104306794937500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4203038692602351 : Int) * 1 ≤ (1 : Int) * 104306794937500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P03AtanReduced = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4203038692602351 : Int) * 104306794937500000 = (4203038692602351 : Int) * 104306794937500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P03AtanMagnitude = q11EdgeS005G015082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P03AtanIndex_exact : atIdx q11EdgeS005G015082P03AtanReduced = q11EdgeS005G015082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G015082P03AtanReduced = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (104306794937500000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (4203038692602351 : Int) * 8 < (1 : Int) * 104306794937500000 := by decide +kernel
  have hBridge13 : q11EdgeS005G015082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G015082P03AtanIndex]
theorem q11EdgeS005G015082P03AtanRatio_exact : (q11EdgeS005G015082P03AtanReduced - (q11EdgeS005G015082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082P03AtanReduced * ((q11EdgeS005G015082P03AtanIndex : Rat) / 4)) = q11EdgeS005G015082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G015082P03AtanReduced = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G015082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G015082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G015082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4203038692602351 : Int) * 1 - (0 : Int) * 104306794937500000) * (104306794937500000 : Int) = (4203038692602351 : Int) * 104306794937500000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082P03AtanReduced - ((q11EdgeS005G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4203038692602351) (104306794937500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4203038692602351 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 104306794937500000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P03AtanReduced * ((q11EdgeS005G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082P03AtanReduced * ((q11EdgeS005G015082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4203038692602351 : Int) * 1 * (104306794937500000 : Int) = (4203038692602351 : Int) * 104306794937500000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082P03AtanReduced - ((q11EdgeS005G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P03AtanReduced * ((q11EdgeS005G015082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4203038692602351) (104306794937500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082P03AtanRatio = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (104306794937500000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4203038692602351 : Int) * 104306794937500000 = (4203038692602351 : Int) * 104306794937500000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082P03AtanReduced - ((q11EdgeS005G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P03AtanReduced * ((q11EdgeS005G015082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082P03AtanDown_exact : rdn q11EdgeS005G015082P03AtanRatio = q11EdgeS005G015082P03AtanDown := by
  have hBridge1 : q11EdgeS005G015082P03AtanRatio = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (104306794937500000 : Nat) := by decide +kernel
  have hInt3 : (44304782994 : Int) * 104306794937500000 ≤ (4203038692602351 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4203038692602351 : Int) * 1099511627776 < ((44304782994 : Int)+1) * 104306794937500000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082P03AtanRatio) = N3.frac (44304782994) 1099511627776 := root129_rdn_cert (44304782994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (44304782994 : Int) * 549755813888 = (22152391497 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082P03AtanRatio) = q11EdgeS005G015082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082P03AtanUp_exact : rup q11EdgeS005G015082P03AtanRatio = q11EdgeS005G015082P03AtanUp := by
  have hBridge1 : q11EdgeS005G015082P03AtanRatio = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (104306794937500000 : Nat) := by decide +kernel
  have hInt3 : ((44304782995 : Int)-1) * 104306794937500000 < (4203038692602351 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4203038692602351 : Int) * 1099511627776 ≤ (44304782995 : Int) * 104306794937500000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082P03AtanRatio) = N3.frac (44304782995) 1099511627776 := root129_rup_cert (44304782995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P03AtanUp = N3.frac (44304782995) (1099511627776) := by simp only [q11EdgeS005G015082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (44304782995 : Int) * 1099511627776 = (44304782995 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082P03AtanRatio) = q11EdgeS005G015082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082P03AtanH0 : Rat := ((970340484361659308284491356500432971489218636148116321299305024519806828702086577107263085533000427016700868876300402093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G015082P03AtanH1 : Rat := ((3209198398003003898638328388998055807394188126065131256927343186286946151234214749016554039387049 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G015082P03AtanH2 : Rat := ((2123275607630189536513975048585868970920228186363470039155587917155729293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G015082P03AtanH3 : Rat := ((1003515156351443358993630434151603103320919823975 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G015082P03AtanH4 : Rat := ((3320129447898903009332903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G015082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P03AtanP1 : Rat := ((490728449036357901009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G015082P03AtanP2 : Rat := ((240814410693629313743406107047780243218081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G015082P03AtanP3 : Rat := ((118174482265289233819775708504708530113780909202477932596943729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G015082P03AtanP4 : Rat := ((57991580397719968376768091002364586336202531247016564623522448083312975394925322561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G015082P03AtanP5 : Rat := ((28458118305740375357316220389826373453305135923661360259063697447772479717429300955358185447620232364049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G015082P03AtanP6 : Rat := ((13965208258669159644036128998137477768878537952265255336944335957887971983449676890097895400256029403671809892918671592425441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G015082P03AtanH6_exact : hsum (-q11EdgeS005G015082P03AtanDown ^ 2) 6 0 = q11EdgeS005G015082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge8 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (-490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082P03AtanH5_exact : hsum (-q11EdgeS005G015082P03AtanDown ^ 2) 5 1 = q11EdgeS005G015082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge8 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (-490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-490728449036357901009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH6)) = q11EdgeS005G015082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P03AtanDown ^ 2) 5 0 q11EdgeS005G015082P03AtanH6 q11EdgeS005G015082P03AtanH5 q11EdgeS005G015082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f5c1519b95c17cd : q11EdgeS005G015082P03AtanH4 = N3.frac (3320129447898903009332903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanH4_exact : hsum (-q11EdgeS005G015082P03AtanDown ^ 2) 4 2 = q11EdgeS005G015082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge8 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (-490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P03AtanH4 = N3.frac (3320129447898903009332903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5f5c1519b95c17cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-490728449036357901009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-490728449036357901009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH5) = N3.frac (-490728449036357901009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-490728449036357901009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320129447898903009332903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH5)) = N3.frac (3320129447898903009332903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320129447898903009332903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320129447898903009332903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH5)) = q11EdgeS005G015082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P03AtanDown ^ 2) 4 1 q11EdgeS005G015082P03AtanH5 q11EdgeS005G015082P03AtanH4 q11EdgeS005G015082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a00d5e7fbd4abeac : q11EdgeS005G015082P03AtanH3 = N3.frac (1003515156351443358993630434151603103320919823975) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanH3_exact : hsum (-q11EdgeS005G015082P03AtanDown ^ 2) 3 3 = q11EdgeS005G015082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge8 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (-490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P03AtanH3 = N3.frac (1003515156351443358993630434151603103320919823975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a00d5e7fbd4abeac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P03AtanH4 = N3.frac (3320129447898903009332903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5f5c1519b95c17cd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-490728449036357901009 : Int) * (3320129447898903009332903 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-181031330507485324486126905834496098933399903 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH4) = N3.frac (-181031330507485324486126905834496098933399903) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-181031330507485324486126905834496098933399903 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003515156351443358993630434151603103320919823975 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH4)) = N3.frac (1003515156351443358993630434151603103320919823975) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003515156351443358993630434151603103320919823975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003515156351443358993630434151603103320919823975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH4)) = q11EdgeS005G015082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P03AtanDown ^ 2) 3 2 q11EdgeS005G015082P03AtanH4 q11EdgeS005G015082P03AtanH3 q11EdgeS005G015082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0ba3b53f45713e5e : q11EdgeS005G015082P03AtanH2 = N3.frac (2123275607630189536513975048585868970920228186363470039155587917155729293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanH2_exact : hsum (-q11EdgeS005G015082P03AtanDown ^ 2) 2 4 = q11EdgeS005G015082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge8 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (-490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P03AtanH2 = N3.frac (2123275607630189536513975048585868970920228186363470039155587917155729293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ba3b53f45713e5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P03AtanH3 = N3.frac (1003515156351443358993630434151603103320919823975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a00d5e7fbd4abeac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-490728449036357901009 : Int) * (1003515156351443358993630434151603103320919823975 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-492453436260822003185951399090973686942675413001803966893908754890775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH3) = N3.frac (-492453436260822003185951399090973686942675413001803966893908754890775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-492453436260822003185951399090973686942675413001803966893908754890775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123275607630189536513975048585868970920228186363470039155587917155729293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH3)) = N3.frac (2123275607630189536513975048585868970920228186363470039155587917155729293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123275607630189536513975048585868970920228186363470039155587917155729293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123275607630189536513975048585868970920228186363470039155587917155729293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH3)) = q11EdgeS005G015082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P03AtanDown ^ 2) 2 3 q11EdgeS005G015082P03AtanH3 q11EdgeS005G015082P03AtanH2 q11EdgeS005G015082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_acc54c9c5b3b0d4f : q11EdgeS005G015082P03AtanH1 = N3.frac (3209198398003003898638328388998055807394188126065131256927343186286946151234214749016554039387049) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanH1_exact : hsum (-q11EdgeS005G015082P03AtanDown ^ 2) 1 5 = q11EdgeS005G015082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge8 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (-490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P03AtanH1 = N3.frac (3209198398003003898638328388998055807394188126065131256927343186286946151234214749016554039387049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_acc54c9c5b3b0d4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P03AtanH2 = N3.frac (2123275607630189536513975048585868970920228186363470039155587917155729293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ba3b53f45713e5e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-490728449036357901009 : Int) * (2123275607630189536513975048585868970920228186363470039155587917155729293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1041951745809093321186574598665725819178490670101190958608285575646327746858901055472095556637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH2) = N3.frac (-1041951745809093321186574598665725819178490670101190958608285575646327746858901055472095556637) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1041951745809093321186574598665725819178490670101190958608285575646327746858901055472095556637 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3209198398003003898638328388998055807394188126065131256927343186286946151234214749016554039387049 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH2)) = N3.frac (3209198398003003898638328388998055807394188126065131256927343186286946151234214749016554039387049) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3209198398003003898638328388998055807394188126065131256927343186286946151234214749016554039387049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3209198398003003898638328388998055807394188126065131256927343186286946151234214749016554039387049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH2)) = q11EdgeS005G015082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P03AtanDown ^ 2) 1 4 q11EdgeS005G015082P03AtanH2 q11EdgeS005G015082P03AtanH1 q11EdgeS005G015082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6f875c0543bb612a : q11EdgeS005G015082P03AtanH0 = N3.frac (970340484361659308284491356500432971489218636148116321299305024519806828702086577107263085533000427016700868876300402093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanH0_exact : hsum (-q11EdgeS005G015082P03AtanDown ^ 2) 0 6 = q11EdgeS005G015082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge8 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (-490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P03AtanH0 = N3.frac (970340484361659308284491356500432971489218636148116321299305024519806828702086577107263085533000427016700868876300402093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6f875c0543bb612a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P03AtanH1 = N3.frac (3209198398003003898638328388998055807394188126065131256927343186286946151234214749016554039387049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_acc54c9c5b3b0d4f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-490728449036357901009 : Int) * (3209198398003003898638328388998055807394188126065131256927343186286946151234214749016554039387049 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-524948317500659506064191567105672667946139476152284598940924960807755747604692357984434987363894372774444804859544147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH1) = N3.frac (-524948317500659506064191567105672667946139476152284598940924960807755747604692357984434987363894372774444804859544147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-524948317500659506064191567105672667946139476152284598940924960807755747604692357984434987363894372774444804859544147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970340484361659308284491356500432971489218636148116321299305024519806828702086577107263085533000427016700868876300402093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH1)) = N3.frac (970340484361659308284491356500432971489218636148116321299305024519806828702086577107263085533000427016700868876300402093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970340484361659308284491356500432971489218636148116321299305024519806828702086577107263085533000427016700868876300402093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970340484361659308284491356500432971489218636148116321299305024519806828702086577107263085533000427016700868876300402093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P03AtanDown ^ 2)) * q11EdgeS005G015082P03AtanH1)) = q11EdgeS005G015082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P03AtanDown ^ 2) 0 5 q11EdgeS005G015082P03AtanH1 q11EdgeS005G015082P03AtanH0 q11EdgeS005G015082P03AtanH1_exact hBridge33
theorem q11EdgeS005G015082P03AtanP0_exact : (q11EdgeS005G015082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G015082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf07aa4db8f53c71 : q11EdgeS005G015082P03AtanP1 = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanP1_exact : (q11EdgeS005G015082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G015082P03AtanP1 = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf07aa4db8f53c71
  have hBridge2 : q11EdgeS005G015082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge10 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (490728449036357901009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P03AtanP0 * (q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (490728449036357901009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (490728449036357901009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P03AtanP0 * (q11EdgeS005G015082P03AtanDown ^ 2)) = q11EdgeS005G015082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03AtanDown ^ 2) 0 q11EdgeS005G015082P03AtanP0 q11EdgeS005G015082P03AtanP1 q11EdgeS005G015082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fc4bbc391fe453b9 : q11EdgeS005G015082P03AtanP2 = N3.frac (240814410693629313743406107047780243218081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanP2_exact : (q11EdgeS005G015082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G015082P03AtanP2 = N3.frac (240814410693629313743406107047780243218081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fc4bbc391fe453b9
  have hBridge2 : q11EdgeS005G015082P03AtanP1 = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf07aa4db8f53c71
  have hBridge3 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge10 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (490728449036357901009 : Int) * (490728449036357901009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (240814410693629313743406107047780243218081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P03AtanP1 * (q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (240814410693629313743406107047780243218081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240814410693629313743406107047780243218081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (240814410693629313743406107047780243218081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P03AtanP1 * (q11EdgeS005G015082P03AtanDown ^ 2)) = q11EdgeS005G015082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03AtanDown ^ 2) 1 q11EdgeS005G015082P03AtanP1 q11EdgeS005G015082P03AtanP2 q11EdgeS005G015082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b9808241cdd533c5 : q11EdgeS005G015082P03AtanP3 = N3.frac (118174482265289233819775708504708530113780909202477932596943729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanP3_exact : (q11EdgeS005G015082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G015082P03AtanP3 = N3.frac (118174482265289233819775708504708530113780909202477932596943729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b9808241cdd533c5
  have hBridge2 : q11EdgeS005G015082P03AtanP2 = N3.frac (240814410693629313743406107047780243218081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fc4bbc391fe453b9
  have hBridge3 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge10 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (240814410693629313743406107047780243218081 : Int) * (490728449036357901009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (118174482265289233819775708504708530113780909202477932596943729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P03AtanP2 * (q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (118174482265289233819775708504708530113780909202477932596943729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118174482265289233819775708504708530113780909202477932596943729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (118174482265289233819775708504708530113780909202477932596943729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P03AtanP2 * (q11EdgeS005G015082P03AtanDown ^ 2)) = q11EdgeS005G015082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03AtanDown ^ 2) 2 q11EdgeS005G015082P03AtanP2 q11EdgeS005G015082P03AtanP3 q11EdgeS005G015082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0321bcf78f1adab : q11EdgeS005G015082P03AtanP4 = N3.frac (57991580397719968376768091002364586336202531247016564623522448083312975394925322561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanP4_exact : (q11EdgeS005G015082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G015082P03AtanP4 = N3.frac (57991580397719968376768091002364586336202531247016564623522448083312975394925322561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f0321bcf78f1adab
  have hBridge2 : q11EdgeS005G015082P03AtanP3 = N3.frac (118174482265289233819775708504708530113780909202477932596943729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b9808241cdd533c5
  have hBridge3 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge10 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118174482265289233819775708504708530113780909202477932596943729 : Int) * (490728449036357901009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (57991580397719968376768091002364586336202531247016564623522448083312975394925322561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P03AtanP3 * (q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (57991580397719968376768091002364586336202531247016564623522448083312975394925322561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57991580397719968376768091002364586336202531247016564623522448083312975394925322561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (57991580397719968376768091002364586336202531247016564623522448083312975394925322561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P03AtanP3 * (q11EdgeS005G015082P03AtanDown ^ 2)) = q11EdgeS005G015082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03AtanDown ^ 2) 3 q11EdgeS005G015082P03AtanP3 q11EdgeS005G015082P03AtanP4 q11EdgeS005G015082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9bef53ecd8b65201 : q11EdgeS005G015082P03AtanP5 = N3.frac (28458118305740375357316220389826373453305135923661360259063697447772479717429300955358185447620232364049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanP5_exact : (q11EdgeS005G015082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G015082P03AtanP5 = N3.frac (28458118305740375357316220389826373453305135923661360259063697447772479717429300955358185447620232364049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9bef53ecd8b65201
  have hBridge2 : q11EdgeS005G015082P03AtanP4 = N3.frac (57991580397719968376768091002364586336202531247016564623522448083312975394925322561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f0321bcf78f1adab
  have hBridge3 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge10 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57991580397719968376768091002364586336202531247016564623522448083312975394925322561 : Int) * (490728449036357901009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (28458118305740375357316220389826373453305135923661360259063697447772479717429300955358185447620232364049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P03AtanP4 * (q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (28458118305740375357316220389826373453305135923661360259063697447772479717429300955358185447620232364049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28458118305740375357316220389826373453305135923661360259063697447772479717429300955358185447620232364049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (28458118305740375357316220389826373453305135923661360259063697447772479717429300955358185447620232364049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P03AtanP4 * (q11EdgeS005G015082P03AtanDown ^ 2)) = q11EdgeS005G015082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03AtanDown ^ 2) 4 q11EdgeS005G015082P03AtanP4 q11EdgeS005G015082P03AtanP5 q11EdgeS005G015082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1657efd0a86f9fc3 : q11EdgeS005G015082P03AtanP6 = N3.frac (13965208258669159644036128998137477768878537952265255336944335957887971983449676890097895400256029403671809892918671592425441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanP6_exact : (q11EdgeS005G015082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G015082P03AtanP6 = N3.frac (13965208258669159644036128998137477768878537952265255336944335957887971983449676890097895400256029403671809892918671592425441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1657efd0a86f9fc3
  have hBridge2 : q11EdgeS005G015082P03AtanP5 = N3.frac (28458118305740375357316220389826373453305135923661360259063697447772479717429300955358185447620232364049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9bef53ecd8b65201
  have hBridge3 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22152391497 : Int) * (22152391497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (490728449036357901009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P03AtanDown ^ 2) = (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanDown) := pow_two q11EdgeS005G015082P03AtanDown
  have hBridge10 : (q11EdgeS005G015082P03AtanDown ^ 2) = N3.frac (490728449036357901009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28458118305740375357316220389826373453305135923661360259063697447772479717429300955358185447620232364049 : Int) * (490728449036357901009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (13965208258669159644036128998137477768878537952265255336944335957887971983449676890097895400256029403671809892918671592425441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P03AtanP5 * (q11EdgeS005G015082P03AtanDown ^ 2)) = N3.frac (13965208258669159644036128998137477768878537952265255336944335957887971983449676890097895400256029403671809892918671592425441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13965208258669159644036128998137477768878537952265255336944335957887971983449676890097895400256029403671809892918671592425441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (13965208258669159644036128998137477768878537952265255336944335957887971983449676890097895400256029403671809892918671592425441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P03AtanP5 * (q11EdgeS005G015082P03AtanDown ^ 2)) = q11EdgeS005G015082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P03AtanDown ^ 2) 5 q11EdgeS005G015082P03AtanP5 q11EdgeS005G015082P03AtanP6 q11EdgeS005G015082P03AtanP5_exact hBridge19
def q11EdgeS005G015082P03AtanSeries : QI := ⟨((84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Rat) / (5005 * 2 ^ 507)), ((84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G015082P03AtanShifted : QI := ⟨((84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Rat) / (5005 * 2 ^ 507)), ((84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G015082P03AtanPositive : QI := ⟨((84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Rat) / (5005 * 2 ^ 507)), ((84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G015082P03AtanValue : QI := ⟨((22140413667 : Rat) / 549755813888), ((5535103417 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_b159b287d0422b2e : q11EdgeS005G015082P03AtanSeries.lo = N3.frac (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f8737e44f8b1dda : q11EdgeS005G015082P03AtanSeries.hi = N3.frac (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanSeries_exact : atser q11EdgeS005G015082P03AtanRatio = q11EdgeS005G015082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082P03AtanRatio q11EdgeS005G015082P03AtanDown q11EdgeS005G015082P03AtanUp q11EdgeS005G015082P03AtanH0 q11EdgeS005G015082P03AtanP6 q11EdgeS005G015082P03AtanSeries
    q11EdgeS005G015082P03AtanDown_exact q11EdgeS005G015082P03AtanUp_exact q11EdgeS005G015082P03AtanH0_exact q11EdgeS005G015082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P03AtanDown = N3.frac (22152391497) (549755813888) := by simp only [q11EdgeS005G015082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P03AtanUp = N3.frac (44304782995) (1099511627776) := by simp only [q11EdgeS005G015082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P03AtanH0 = N3.frac (970340484361659308284491356500432971489218636148116321299305024519806828702086577107263085533000427016700868876300402093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6f875c0543bb612a
  have hBridge7 : q11EdgeS005G015082P03AtanP6 = N3.frac (13965208258669159644036128998137477768878537952265255336944335957887971983449676890097895400256029403671809892918671592425441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1657efd0a86f9fc3
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (22152391497 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G015082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (22152391497 : Int) * (970340484361659308284491356500432971489218636148116321299305024519806828702086577107263085533000427016700868876300402093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (21495362294968083133652267982710187034436210342581468828517644617181945300222638236868769632903222372342133404687868972142654203221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanH0) = N3.frac (21495362294968083133652267982710187034436210342581468828517644617181945300222638236868769632903222372342133404687868972142654203221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22152391497 : Int) * (13965208258669159644036128998137477768878537952265255336944335957887971983449676890097895400256029403671809892918671592425441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (309362760683176868634681490779135791364331455359552634214659577835828860644744847067602021562227077384881382050492061096580788814875177 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanP6) = N3.frac (309362760683176868634681490779135791364331455359552634214659577835828860644744847067602021562227077384881382050492061096580788814875177) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (309362760683176868634681490779135791364331455359552634214659577835828860644744847067602021562227077384881382050492061096580788814875177 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (309362760683176868634681490779135791364331455359552634214659577835828860644744847067602021562227077384881382050492061096580788814875177 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanP6) / (13 : Rat)) = N3.frac (309362760683176868634681490779135791364331455359552634214659577835828860644744847067602021562227077384881382050492061096580788814875177) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21495362294968083133652267982710187034436210342581468828517644617181945300222638236868769632903222372342133404687868972142654203221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (309362760683176868634681490779135791364331455359552634214659577835828860644744847067602021562227077384881382050492061096580788814875177 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanH0) - ((q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanP6) / (13 : Rat))) = N3.frac (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21495362294968083133652267982710187034436210342581468828517644617181945300222638236868769632903222372342133404687868972142654203221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (309362760683176868634681490779135791364331455359552634214659577835828860644744847067602021562227077384881382050492061096580788814875177 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (84455470061162480491980370427327684182558504256155397515706942644604460810946637080057138221023145364887548090525534763123753804604017724617131311947270057 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanH0) + ((q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanP6) / (13 : Rat))) = N3.frac (84455470061162480491980370427327684182558504256155397515706942644604460810946637080057138221023145364887548090525534763123753804604017724617131311947270057) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((44304782995 : Int) * 549755813888 - (22152391497 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G015082P03AtanUp - q11EdgeS005G015082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((84455470061162480491980370427327684182558504256155397515706942644604460810946637080057138221023145364887548090525534763123753804604017724617131311947270057 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanH0) + ((q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P03AtanUp - q11EdgeS005G015082P03AtanDown)) = N3.frac (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G015082P03AtanSeries.lo = N3.frac (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b159b287d0422b2e
  have hBridge52 : q11EdgeS005G015082P03AtanSeries.hi = N3.frac (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f8737e44f8b1dda
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanH0) - ((q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanP6) / (13 : Rat))) = q11EdgeS005G015082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanH0) + ((q11EdgeS005G015082P03AtanDown * q11EdgeS005G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P03AtanUp - q11EdgeS005G015082P03AtanDown)) = q11EdgeS005G015082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5bab4baf9f6541e3 : q11EdgeS005G015082P03AtanShifted.lo = N3.frac (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b92f95d47c13956 : q11EdgeS005G015082P03AtanShifted.hi = N3.frac (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanShifted_exact : atanS q11EdgeS005G015082P03AtanReduced = q11EdgeS005G015082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082P03AtanReduced q11EdgeS005G015082P03AtanRatio q11EdgeS005G015082P03AtanIndex q11EdgeS005G015082P03AtanSeries q11EdgeS005G015082P03AtanShifted
    q11EdgeS005G015082P03AtanIndex_exact q11EdgeS005G015082P03AtanRatio_exact q11EdgeS005G015082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P03AtanSeries.lo = N3.frac (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b159b287d0422b2e
  have hBridge5 : q11EdgeS005G015082P03AtanSeries.hi = N3.frac (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f8737e44f8b1dda
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G015082P03AtanSeries.lo) = N3.frac (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G015082P03AtanSeries.hi) = N3.frac (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G015082P03AtanShifted.lo = N3.frac (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bab4baf9f6541e3
  have hBridge17 : q11EdgeS005G015082P03AtanShifted.hi = N3.frac (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b92f95d47c13956
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G015082P03AtanSeries.lo) = q11EdgeS005G015082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G015082P03AtanSeries.hi) = q11EdgeS005G015082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G015082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_62390eec0980710f : q11EdgeS005G015082P03AtanPositive.lo = N3.frac (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0aaee3c8443e3c2d : q11EdgeS005G015082P03AtanPositive.hi = N3.frac (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P03AtanPositive_exact : atanP q11EdgeS005G015082P03AtanMagnitude = q11EdgeS005G015082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082P03AtanMagnitude q11EdgeS005G015082P03AtanReduced q11EdgeS005G015082P03AtanShifted q11EdgeS005G015082P03AtanPositive
    q11EdgeS005G015082P03AtanReduced_exact q11EdgeS005G015082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P03AtanMagnitude = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (104306794937500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4203038692602351 : Int) * 1 ≤ (1 : Int) * 104306794937500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P03AtanShifted.lo = N3.frac (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bab4baf9f6541e3
  have hBridge10 : q11EdgeS005G015082P03AtanShifted.hi = N3.frac (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b92f95d47c13956
  have hBridge11 : q11EdgeS005G015082P03AtanPositive.lo = N3.frac (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62390eec0980710f
  have hBridge12 : q11EdgeS005G015082P03AtanPositive.hi = N3.frac (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0aaee3c8443e3c2d
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt15 : (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G015082P03AtanShifted.lo = q11EdgeS005G015082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G015082P03AtanShifted.hi = q11EdgeS005G015082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G015082P03AtanValue_exact : atanI q11EdgeS005G015082P03AtanArgument = q11EdgeS005G015082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082P03AtanArgument q11EdgeS005G015082P03AtanMagnitude q11EdgeS005G015082P03AtanPositive q11EdgeS005G015082P03AtanValue
    q11EdgeS005G015082P03AtanMagnitude_exact q11EdgeS005G015082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P03AtanArgument = N3.frac (4203038692602351) (104306794937500000) := by simp only [q11EdgeS005G015082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (104306794937500000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 104306794937500000 ≤ (4203038692602351 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G015082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P03AtanPositive.lo = N3.frac (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62390eec0980710f
  have hBridge10 : q11EdgeS005G015082P03AtanPositive.hi = N3.frac (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0aaee3c8443e3c2d
  have hInt11 : 0 < ((5005 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (44280827334 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) ≤ (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1989534378818700718351813343268105194731970001979205173291330625957087581930280160250943421765327264687983734231177739992443361609441150162590167260496658432 rfl
  have hInt13 : (84455470061162480253771044701281495333853756356220838165171722017748932465658762146468915524569613122833991487610685176765089625725130680249923924493383767 : Int) * 1099511627776 < ((44280827334 : Int)+1) * ((5005 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 107530580223883609253436504107527926144099558397823853443245156100019573398410546589474730182339974549160311088302343898901581624114868043094220654361182207 rfl
  have hBridge14 : (rdn q11EdgeS005G015082P03AtanPositive.lo) = N3.frac (44280827334) 1099511627776 := root129_rdn_cert (44280827334 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5005 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt16 : ((44280827336 : Int)-1) * ((5005 * 2 ^ 507 : Nat) : Int) < (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1989534640732624198820251484868561947408734917363466981544543697269066729475774793731354599570532126129042869250592875872510894520866876617385002115606249471 rfl
  have hInt17 : (84455470063069749961503263630216465204911384793297943133875665863604714788354472230544556058999479843138619540190443673067923744495584755656540231375734697 : Int) * 1099511627776 ≤ (44280827336 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 107530318309960128784998362507071173467334643013562045190032084788040425852915913109063552377135113108101176068887208018834048712689141588299385799251591168 rfl
  have hBridge18 : (rup q11EdgeS005G015082P03AtanPositive.hi) = N3.frac (44280827336) 1099511627776 := root129_rup_cert (44280827336 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G015082P03AtanValue.lo = N3.frac (22140413667) (549755813888) := by simp only [q11EdgeS005G015082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G015082P03AtanValue.hi = N3.frac (5535103417) (137438953472) := by simp only [q11EdgeS005G015082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (44280827334 : Int) * 549755813888 = (22140413667 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G015082P03AtanPositive.lo) = q11EdgeS005G015082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (44280827336 : Int) * 137438953472 = (5535103417 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G015082P03AtanPositive.hi) = q11EdgeS005G015082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G015082P03 : EV := ⟨⟨((392347953 : Rat) / 137438953472), ((784695907 : Rat) / 274877906944)⟩, ⟨((147022350289 : Rat) / 2199023255552), ((147022350291 : Rat) / 2199023255552)⟩, ⟨((22140413667 : Rat) / 549755813888), ((5535103417 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G015082P03AtU_exact : edge q11EdgeS005G015082P03U q11EdgeS005G015082Y = q11EdgeS005G015082P03 := by
  refine q11Edge082_exact q11EdgeS005G015082P03U q11EdgeS005G015082Y q11EdgeS005G015082P03LogArgument q11EdgeS005G015082P03AtanArgument q11EdgeS005G015082P03LogValue q11EdgeS005G015082P03AtanValue q11EdgeS005G015082P03
    q11EdgeS005G015082P03LogArgument_exact q11EdgeS005G015082P03AtanArgument_exact q11EdgeS005G015082P03LogValue_exact q11EdgeS005G015082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P03U = N3.frac (4203038692602351) (97640236464651250) := by simp only [q11EdgeS005G015082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (97640236464651250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 97640236464651250 ≤ (4203038692602351 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G015082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082P03LogValue.lo = N3.frac (147022350289) (1099511627776) := by simp only [q11EdgeS005G015082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082P03LogValue.hi = N3.frac (147022350291) (1099511627776) := by simp only [q11EdgeS005G015082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (147022350289 : Int) * (2199023255552 : Int) = (147022350289 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.lo) = N3.frac (147022350289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (147022350291 : Int) * (2199023255552 : Int) = (147022350291 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.hi) = N3.frac (147022350291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082P03AtanValue.lo = N3.frac (22140413667) (549755813888) := by simp only [q11EdgeS005G015082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082P03AtanValue.hi = N3.frac (5535103417) (137438953472) := by simp only [q11EdgeS005G015082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((147022350289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2052000905263 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2052000905263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (97640236464651250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4203038692602351 : Int) * (-2052000905263 : Int) * (214713150663364494743306240000 : Int) = (-8624639202075440233282073313 : Int) * 97640236464651250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.lo) - (1 : Rat))) = N3.frac (-8624639202075440233282073313) (214713150663364494743306240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (22140413667 : Int) * (2683914383292056184291328 : Int) = (115469779409759570540625 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082P03AtanValue.lo) = N3.frac (115469779409759570540625) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-8624639202075440233282073313 : Int) * 2683914383292056184291328 + (115469779409759570540625 : Int) * 214713150663364494743306240000) * (214713150663364494743306240000 : Int) = (612943150705325409967926687 : Int) * 214713150663364494743306240000 * 2683914383292056184291328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P03AtanValue.lo)) = N3.frac (612943150705325409967926687) (214713150663364494743306240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((147022350291 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2052000905261 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.hi) - (1 : Rat)) = N3.frac (-2052000905261) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (97640236464651250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4203038692602351 : Int) * (-2052000905261 : Int) * (214713150663364494743306240000 : Int) = (-8624639202067034155896868611 : Int) * 97640236464651250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.hi) - (1 : Rat))) = N3.frac (-8624639202067034155896868611) (214713150663364494743306240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (670978595823014046072832 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (5535103417 : Int) * (670978595823014046072832 : Int) = (28867444853743727571875 : Int) * 78112189171721 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082P03AtanValue.hi) = N3.frac (28867444853743727571875) (670978595823014046072832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (670978595823014046072832 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-8624639202067034155896868611 : Int) * 670978595823014046072832 + (28867444853743727571875 : Int) * 214713150663364494743306240000) * (214713150663364494743306240000 : Int) = (612943151130958667103131389 : Int) * 214713150663364494743306240000 * 670978595823014046072832 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P03AtanValue.hi)) = N3.frac (612943151130958667103131389) (214713150663364494743306240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (214713150663364494743306240000 : Nat) := by decide +kernel
  have hInt79 : (3138783624 : Int) * 214713150663364494743306240000 ≤ (612943150705325409967926687 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (612943150705325409967926687 : Int) * 1099511627776 < ((3138783624 : Int)+1) * 214713150663364494743306240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P03AtanValue.lo))) = N3.frac (3138783624) 1099511627776 := root129_rdn_cert (3138783624 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (214713150663364494743306240000 : Nat) := by decide +kernel
  have hInt83 : ((3138783628 : Int)-1) * 214713150663364494743306240000 < (612943151130958667103131389 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (612943151130958667103131389 : Int) * 1099511627776 ≤ (3138783628 : Int) * 214713150663364494743306240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P03AtanValue.hi))) = N3.frac (3138783628) 1099511627776 := root129_rup_cert (3138783628 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082P03.g.lo = N3.frac (392347953) (137438953472) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3138783624 : Int) * 137438953472 = (392347953 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P03AtanValue.lo))) = q11EdgeS005G015082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082P03.g.hi = N3.frac (784695907) (274877906944) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3138783628 : Int) * 274877906944 = (784695907 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P03AtanValue.hi))) = q11EdgeS005G015082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082P03.l.lo = N3.frac (147022350289) (2199023255552) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (147022350289 : Int) * 2199023255552 = (147022350289 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.lo) = q11EdgeS005G015082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082P03.l.hi = N3.frac (147022350291) (2199023255552) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (147022350291 : Int) * 2199023255552 = (147022350291 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P03LogValue.hi) = q11EdgeS005G015082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082P03.a.lo = N3.frac (22140413667) (549755813888) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (22140413667 : Int) * 549755813888 = (22140413667 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082P03AtanValue.lo = q11EdgeS005G015082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082P03.a.hi = N3.frac (5535103417) (137438953472) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (5535103417 : Int) * 137438953472 = (5535103417 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082P03AtanValue.hi = q11EdgeS005G015082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082P03_exact : edge (q11EdgeS005G015082X - pinnedEdge 3) q11EdgeS005G015082Y = q11EdgeS005G015082P03 := by
  rw [q11EdgeS005G015082P03U_exact]
  exact q11EdgeS005G015082P03AtU_exact

end Li2Lean.P0.Q11Data
end
