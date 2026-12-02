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

def q11EdgeS005G015082F03U : Rat := ((1627876056437155029 : Rat) / 390560945858605000)
def q11EdgeS005G015082F03LogArgument : Rat := ((2824058974643522355191775767379990841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082F03AtanArgument : Rat := ((1627876056437155029 : Rat) / 417227179750000000)
theorem q11EdgeS005G015082F03U_exact : q11EdgeS005G015082X + frequencyEdge 3 = q11EdgeS005G015082F03U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 2 + (7 : Int) * 390560945858605000) * (390560945858605000 : Int) = (1627876056437155029 : Int) * 390560945858605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X + frequencyEdge 3) = N3.frac (1627876056437155029) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082F03U = N3.frac (1627876056437155029) (390560945858605000) := by simp only [q11EdgeS005G015082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1627876056437155029 : Int) * 390560945858605000 = (1627876056437155029 : Int) * 390560945858605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X + frequencyEdge 3) = q11EdgeS005G015082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082F03LogArgument_exact : q11EdgeS005G015082F03U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082F03LogArgument := by
  have hBridge1 : q11EdgeS005G015082F03U = N3.frac (1627876056437155029) (390560945858605000) := by simp only [q11EdgeS005G015082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1627876056437155029 : Int) * (1627876056437155029 : Int) * (152537852429968186100652546025000000 : Int) = (2649980455121383545129275767379990841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F03U * q11EdgeS005G015082F03U) = N3.frac (2649980455121383545129275767379990841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03U ^ 2) = (q11EdgeS005G015082F03U * q11EdgeS005G015082F03U) := pow_two q11EdgeS005G015082F03U
  have hBridge8 : (q11EdgeS005G015082F03U ^ 2) = N3.frac (2649980455121383545129275767379990841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83445435950000 : Int) * (83445435950000 : Int) * (6101514097198727444026101841 : Int) = (6963140780885552402500000000 : Int) * 78112189171721 * 78112189171721 := by decide +kernel
  have hBridge14 : (q11EdgeS005G015082Y * q11EdgeS005G015082Y) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G015082Y ^ 2) = (q11EdgeS005G015082Y * q11EdgeS005G015082Y) := pow_two q11EdgeS005G015082Y
  have hBridge16 : (q11EdgeS005G015082Y ^ 2) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := hBridge15.trans hBridge14
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2649980455121383545129275767379990841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (2824058974643522355191775767379990841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082F03U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (2824058974643522355191775767379990841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082F03LogArgument = N3.frac (2824058974643522355191775767379990841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2824058974643522355191775767379990841 : Int) * 152537852429968186100652546025000000 = (2824058974643522355191775767379990841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082F03U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082F03AtanArgument_exact : q11EdgeS005G015082F03U / q11EdgeS005G015082Y = q11EdgeS005G015082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G015082F03U = N3.frac (1627876056437155029) (390560945858605000) := by simp only [q11EdgeS005G015082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1627876056437155029 : Int) * 78112189171721 * (417227179750000000 : Int) = (1627876056437155029 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F03U / q11EdgeS005G015082Y) = N3.frac (1627876056437155029) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082F03AtanArgument = N3.frac (1627876056437155029) (417227179750000000) := by simp only [q11EdgeS005G015082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1627876056437155029 : Int) * 417227179750000000 = (1627876056437155029 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082F03U / q11EdgeS005G015082Y) = q11EdgeS005G015082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082F03LogK : Int := 4
def q11EdgeS005G015082F03LogDown : Rat := ((636130153655 : Rat) / 549755813888)
def q11EdgeS005G015082F03LogUp : Rat := ((1272260307311 : Rat) / 1099511627776)
def q11EdgeS005G015082F03LogY : Rat := ((86374339767 : Rat) / 1185885967543)
theorem q11EdgeS005G015082F03LogK_exact : logRed q11EdgeS005G015082F03LogArgument = q11EdgeS005G015082F03LogK := by
  have hBridge1 : q11EdgeS005G015082F03LogArgument = N3.frac (2824058974643522355191775767379990841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-73118317969907737710171174225829239 : Int) * 2824058974643522355191775767379990841 + (1353699680337106652980299920842768858 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082F03LogArgument.num = (2824058974643522355191775767379990841 : Int) ∧ q11EdgeS005G015082F03LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (-73118317969907737710171174225829239) (1353699680337106652980299920842768858) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 2824058974643522355191775767379990841 := by decide +kernel
  have hInt6 : (2824058974643522355191775767379990841 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2824058974643522355191775767379990841 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 152537852429968186100652546025000000 := by decide +kernel
  have hInt9 : (152537852429968186100652546025000000 : Nat) < 2 ^ (116 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 152537852429968186100652546025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4881211277758981955220881472800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2824058974643522355191775767379990841 : Int) * 1 * (4881211277758981955220881472800000000 : Int) = (2824058974643522355191775767379990841 : Int) * 152537852429968186100652546025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F03LogArgument / pow2z (5 : Int)) = N3.frac (2824058974643522355191775767379990841) (4881211277758981955220881472800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4881211277758981955220881472800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2824058974643522355191775767379990841 : Int) * 3 ≤ (4 : Int) * 4881211277758981955220881472800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (4881211277758981955220881472800000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (2824058974643522355191775767379990841 : Int) * 3 < (2 : Int) * 4881211277758981955220881472800000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G015082F03LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (121 : Int) - 116 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2824058974643522355191775767379990841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G015082F03LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS005G015082F03LogDown_exact : rdn (q11EdgeS005G015082F03LogArgument / pow2z q11EdgeS005G015082F03LogK) = q11EdgeS005G015082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G015082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F03LogArgument = N3.frac (2824058974643522355191775767379990841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2440605638879490977610440736400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2824058974643522355191775767379990841 : Int) * 1 * (2440605638879490977610440736400000000 : Int) = (2824058974643522355191775767379990841 : Int) * 152537852429968186100652546025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F03LogArgument / pow2z q11EdgeS005G015082F03LogK) = N3.frac (2824058974643522355191775767379990841) (2440605638879490977610440736400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2440605638879490977610440736400000000 : Nat) := by decide +kernel
  have hInt17 : (1272260307310 : Int) * 2440605638879490977610440736400000000 ≤ (2824058974643522355191775767379990841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2824058974643522355191775767379990841 : Int) * 1099511627776 < ((1272260307310 : Int)+1) * 2440605638879490977610440736400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082F03LogArgument / pow2z q11EdgeS005G015082F03LogK)) = N3.frac (1272260307310) 1099511627776 := root129_rdn_cert (1272260307310 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082F03LogDown = N3.frac (636130153655) (549755813888) := by simp only [q11EdgeS005G015082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1272260307310 : Int) * 549755813888 = (636130153655 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082F03LogArgument / pow2z q11EdgeS005G015082F03LogK)) = q11EdgeS005G015082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082F03LogUp_exact : rup (q11EdgeS005G015082F03LogArgument / pow2z q11EdgeS005G015082F03LogK) = q11EdgeS005G015082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G015082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F03LogArgument = N3.frac (2824058974643522355191775767379990841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2440605638879490977610440736400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2824058974643522355191775767379990841 : Int) * 1 * (2440605638879490977610440736400000000 : Int) = (2824058974643522355191775767379990841 : Int) * 152537852429968186100652546025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F03LogArgument / pow2z q11EdgeS005G015082F03LogK) = N3.frac (2824058974643522355191775767379990841) (2440605638879490977610440736400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2440605638879490977610440736400000000 : Nat) := by decide +kernel
  have hInt17 : ((1272260307311 : Int)-1) * 2440605638879490977610440736400000000 < (2824058974643522355191775767379990841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2824058974643522355191775767379990841 : Int) * 1099511627776 ≤ (1272260307311 : Int) * 2440605638879490977610440736400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082F03LogArgument / pow2z q11EdgeS005G015082F03LogK)) = N3.frac (1272260307311) 1099511627776 := root129_rup_cert (1272260307311 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082F03LogUp = N3.frac (1272260307311) (1099511627776) := by simp only [q11EdgeS005G015082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1272260307311 : Int) * 1099511627776 = (1272260307311 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082F03LogArgument / pow2z q11EdgeS005G015082F03LogK)) = q11EdgeS005G015082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082F03LogY_exact : logCoordinate q11EdgeS005G015082F03LogDown = q11EdgeS005G015082F03LogY := by
  have hBridge1 : q11EdgeS005G015082F03LogDown = N3.frac (636130153655) (549755813888) := by simp only [q11EdgeS005G015082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((636130153655 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (86374339767 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082F03LogDown - (1 : Rat)) = N3.frac (86374339767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((636130153655 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1185885967543 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082F03LogDown + (1 : Rat)) = N3.frac (1185885967543) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (86374339767 : Int) * 549755813888 * (1185885967543 : Int) = (86374339767 : Int) * 549755813888 * (1185885967543 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082F03LogDown - (1 : Rat)) / (q11EdgeS005G015082F03LogDown + (1 : Rat))) = N3.frac (86374339767) (1185885967543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082F03LogDown = ((q11EdgeS005G015082F03LogDown - (1 : Rat)) / (q11EdgeS005G015082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082F03LogDown = N3.frac (86374339767) (1185885967543) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (86374339767 : Int) * 1185885967543 = (86374339767 : Int) * 1185885967543 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082F03LogDown = q11EdgeS005G015082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082F03LogH0 : Rat := ((2121581776530075891073672638637980445349696081202884022825739746506962755844883986406161778384587047413218868800334562828748 : Rat) / 2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865)
def q11EdgeS005G015082F03LogH1 : Rat := ((1510739456742458959754946020076853617708141675612700902129408047186212115884943326349820560593590241 : Rat) / 4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155)
def q11EdgeS005G015082F03LogH2 : Rat := ((214979797224962869994335545291246449267917837164729109579526428480723676768 : Rat) / 1070824527661010821572987064947624282123884160502303026117310587687590298865)
def q11EdgeS005G015082F03LogH3 : Rat := ((21845420295593999880701956155390361918624392067991 : Rat) / 152286864787579512293729490801150293635564501677677)
def q11EdgeS005G015082F03LogH4 : Rat := ((15536725547301036162553940 : Rat) / 139226227273524327696228051)
def q11EdgeS005G015082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082F03LogP1 : Rat := ((7460526570185157614289 : Rat) / 1406325528015397249456849)
def q11EdgeS005G015082F03LogP2 : Rat := ((55659456704438711502116075659589194096975521 : Rat) / 1977751490747785873944538841573380436825513008801)
def q11EdgeS005G015082F03LogP3 : Rat := ((415248855625535416314117351701044413989657588324893119178792819569 : Rat) / 2781362409509119017072693675188634499023075741564423444460546981006728049)
def q11EdgeS005G015082F03LogP4 : Rat := ((3097975120633287431331345502896674925991664282543941963417802920697797477644399673221441 : Rat) / 3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601)
def q11EdgeS005G015082F03LogP5 : Rat := ((23112525701257209790357690077835176094394332246606448406672935822645635923791405213865396929182663214762770449 : Rat) / 5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249)
def q11EdgeS005G015082F03LogP6 : Rat := ((172431612098316756164065658322258103063634551706617459896502474608015500568816945303585817398845860016476753785120163751432989345761 : Rat) / 7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401)
theorem q11EdgeS005G015082F03LogH6_exact : hsum (q11EdgeS005G015082F03LogY ^ 2) 6 0 = q11EdgeS005G015082F03LogH6 := by
  have hBridge1 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge8 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082F03LogH5_exact : hsum (q11EdgeS005G015082F03LogY ^ 2) 5 1 = q11EdgeS005G015082F03LogH5 := by
  have hBridge1 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge8 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7460526570185157614289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1406325528015397249456849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH6)) = q11EdgeS005G015082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 5 0 q11EdgeS005G015082F03LogH6 q11EdgeS005G015082F03LogH5 q11EdgeS005G015082F03LogH6_exact hBridge32
theorem q11EdgeS005G015082F03LogH4_exact : hsum (q11EdgeS005G015082F03LogY ^ 2) 4 2 = q11EdgeS005G015082F03LogH4 := by
  have hBridge1 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge8 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F03LogH4 = N3.frac (15536725547301036162553940) (139226227273524327696228051) := by simp only [q11EdgeS005G015082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15469580808169369744025339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7460526570185157614289 : Int) * (1 : Int) * (15469580808169369744025339 : Int) = (7460526570185157614289 : Int) * 1406325528015397249456849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH5) = N3.frac (7460526570185157614289) (15469580808169369744025339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15469580808169369744025339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (139226227273524327696228051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15469580808169369744025339 + (7460526570185157614289 : Int) * 9) * (139226227273524327696228051 : Int) = (15536725547301036162553940 : Int) * 9 * 15469580808169369744025339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH5)) = N3.frac (15536725547301036162553940) (139226227273524327696228051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139226227273524327696228051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (139226227273524327696228051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15536725547301036162553940 : Int) * 139226227273524327696228051 = (15536725547301036162553940 : Int) * 139226227273524327696228051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH5)) = q11EdgeS005G015082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 4 1 q11EdgeS005G015082F03LogH5 q11EdgeS005G015082F03LogH4 q11EdgeS005G015082F03LogH5_exact hBridge32
theorem q11EdgeS005G015082F03LogH3_exact : hsum (q11EdgeS005G015082F03LogY ^ 2) 3 3 = q11EdgeS005G015082F03LogH3 := by
  have hBridge1 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge8 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F03LogH3 = N3.frac (21845420295593999880701956155390361918624392067991) (152286864787579512293729490801150293635564501677677) := by simp only [q11EdgeS005G015082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F03LogH4 = N3.frac (15536725547301036162553940) (139226227273524327696228051) := by simp only [q11EdgeS005G015082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (139226227273524327696228051 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21755266398225644613389927257307184805080643096811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7460526570185157614289 : Int) * (15536725547301036162553940 : Int) * (21755266398225644613389927257307184805080643096811 : Int) = (12879128195479323901718414011882444791964138740 : Int) * 1406325528015397249456849 * 139226227273524327696228051 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH4) = N3.frac (12879128195479323901718414011882444791964138740) (21755266398225644613389927257307184805080643096811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21755266398225644613389927257307184805080643096811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (152286864787579512293729490801150293635564501677677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21755266398225644613389927257307184805080643096811 + (12879128195479323901718414011882444791964138740 : Int) * 7) * (152286864787579512293729490801150293635564501677677 : Int) = (21845420295593999880701956155390361918624392067991 : Int) * 7 * 21755266398225644613389927257307184805080643096811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH4)) = N3.frac (21845420295593999880701956155390361918624392067991) (152286864787579512293729490801150293635564501677677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152286864787579512293729490801150293635564501677677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (152286864787579512293729490801150293635564501677677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21845420295593999880701956155390361918624392067991 : Int) * 152286864787579512293729490801150293635564501677677 = (21845420295593999880701956155390361918624392067991 : Int) * 152286864787579512293729490801150293635564501677677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH4)) = q11EdgeS005G015082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 3 2 q11EdgeS005G015082F03LogH4 q11EdgeS005G015082F03LogH3 q11EdgeS005G015082F03LogH4_exact hBridge32
theorem q11EdgeS005G015082F03LogH2_exact : hsum (q11EdgeS005G015082F03LogY ^ 2) 2 4 = q11EdgeS005G015082F03LogH2 := by
  have hBridge1 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge8 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F03LogH2 = N3.frac (214979797224962869994335545291246449267917837164729109579526428480723676768) (1070824527661010821572987064947624282123884160502303026117310587687590298865) := by simp only [q11EdgeS005G015082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F03LogH3 = N3.frac (21845420295593999880701956155390361918624392067991) (152286864787579512293729490801150293635564501677677) := by simp only [q11EdgeS005G015082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (152286864787579512293729490801150293635564501677677 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (214164905532202164314597412989524856424776832100460605223462117537518059773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7460526570185157614289 : Int) * (21845420295593999880701956155390361918624392067991 : Int) * (214164905532202164314597412989524856424776832100460605223462117537518059773 : Int) = (162978338552141135947626460344318568628201012853700871212862188641123399 : Int) * 1406325528015397249456849 * 152286864787579512293729490801150293635564501677677 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH3) = N3.frac (162978338552141135947626460344318568628201012853700871212862188641123399) (214164905532202164314597412989524856424776832100460605223462117537518059773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (214164905532202164314597412989524856424776832100460605223462117537518059773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1070824527661010821572987064947624282123884160502303026117310587687590298865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 214164905532202164314597412989524856424776832100460605223462117537518059773 + (162978338552141135947626460344318568628201012853700871212862188641123399 : Int) * 5) * (1070824527661010821572987064947624282123884160502303026117310587687590298865 : Int) = (214979797224962869994335545291246449267917837164729109579526428480723676768 : Int) * 5 * 214164905532202164314597412989524856424776832100460605223462117537518059773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH3)) = N3.frac (214979797224962869994335545291246449267917837164729109579526428480723676768) (1070824527661010821572987064947624282123884160502303026117310587687590298865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1070824527661010821572987064947624282123884160502303026117310587687590298865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1070824527661010821572987064947624282123884160502303026117310587687590298865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (214979797224962869994335545291246449267917837164729109579526428480723676768 : Int) * 1070824527661010821572987064947624282123884160502303026117310587687590298865 = (214979797224962869994335545291246449267917837164729109579526428480723676768 : Int) * 1070824527661010821572987064947624282123884160502303026117310587687590298865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH3)) = q11EdgeS005G015082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 2 3 q11EdgeS005G015082F03LogH3 q11EdgeS005G015082F03LogH2 q11EdgeS005G015082F03LogH3_exact hBridge32
theorem q11EdgeS005G015082F03LogH1_exact : hsum (q11EdgeS005G015082F03LogY ^ 2) 1 5 = q11EdgeS005G015082F03LogH1 := by
  have hBridge1 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge8 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F03LogH1 = N3.frac (1510739456742458959754946020076853617708141675612700902129408047186212115884943326349820560593590241) (4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155) := by simp only [q11EdgeS005G015082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F03LogH2 = N3.frac (214979797224962869994335545291246449267917837164729109579526428480723676768) (1070824527661010821572987064947624282123884160502303026117310587687590298865) := by simp only [q11EdgeS005G015082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1070824527661010821572987064947624282123884160502303026117310587687590298865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1505927869274709401039253910498496997241067664093802947350848881777639095606628312436096762831176385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7460526570185157614289 : Int) * (214979797224962869994335545291246449267917837164729109579526428480723676768 : Int) * (1505927869274709401039253910498496997241067664093802947350848881777639095606628312436096762831176385 : Int) = (1603862489249852905230703192785540155691337172965984926186388469524340092771671304574599254137952 : Int) * 1406325528015397249456849 * 1070824527661010821572987064947624282123884160502303026117310587687590298865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH2) = N3.frac (1603862489249852905230703192785540155691337172965984926186388469524340092771671304574599254137952) (1505927869274709401039253910498496997241067664093802947350848881777639095606628312436096762831176385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1505927869274709401039253910498496997241067664093802947350848881777639095606628312436096762831176385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1505927869274709401039253910498496997241067664093802947350848881777639095606628312436096762831176385 + (1603862489249852905230703192785540155691337172965984926186388469524340092771671304574599254137952 : Int) * 3) * (4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155 : Int) = (1510739456742458959754946020076853617708141675612700902129408047186212115884943326349820560593590241 : Int) * 3 * 1505927869274709401039253910498496997241067664093802947350848881777639095606628312436096762831176385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH2)) = N3.frac (1510739456742458959754946020076853617708141675612700902129408047186212115884943326349820560593590241) (4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1510739456742458959754946020076853617708141675612700902129408047186212115884943326349820560593590241 : Int) * 4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155 = (1510739456742458959754946020076853617708141675612700902129408047186212115884943326349820560593590241 : Int) * 4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH2)) = q11EdgeS005G015082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 1 4 q11EdgeS005G015082F03LogH2 q11EdgeS005G015082F03LogH1 q11EdgeS005G015082F03LogH2_exact hBridge32
theorem q11EdgeS005G015082F03LogH0_exact : hsum (q11EdgeS005G015082F03LogY ^ 2) 0 6 = q11EdgeS005G015082F03LogH0 := by
  have hBridge1 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge8 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F03LogH0 = N3.frac (2121581776530075891073672638637980445349696081202884022825739746506962755844883986406161778384587047413218868800334562828748) (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865) := by simp only [q11EdgeS005G015082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F03LogH1 = N3.frac (1510739456742458959754946020076853617708141675612700902129408047186212115884943326349820560593590241) (4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155) := by simp only [q11EdgeS005G015082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7460526570185157614289 : Int) * (1510739456742458959754946020076853617708141675612700902129408047186212115884943326349820560593590241 : Int) * (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 : Int) = (3756970619218068543336343029392946108685873062839064822115826981930182834060112041296326771121226563438651034909597517883 : Int) * 1406325528015397249456849 * 4517783607824128203117761731495490991723202992281408842052546645332917286819884937308290288493529155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH1) = N3.frac (3756970619218068543336343029392946108685873062839064822115826981930182834060112041296326771121226563438651034909597517883) (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 + (3756970619218068543336343029392946108685873062839064822115826981930182834060112041296326771121226563438651034909597517883 : Int) * 1) * (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 : Int) = (2121581776530075891073672638637980445349696081202884022825739746506962755844883986406161778384587047413218868800334562828748 : Int) * 1 * 2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH1)) = N3.frac (2121581776530075891073672638637980445349696081202884022825739746506962755844883986406161778384587047413218868800334562828748) (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2121581776530075891073672638637980445349696081202884022825739746506962755844883986406161778384587047413218868800334562828748 : Int) * 2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 = (2121581776530075891073672638637980445349696081202884022825739746506962755844883986406161778384587047413218868800334562828748 : Int) * 2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082F03LogY ^ 2) * q11EdgeS005G015082F03LogH1)) = q11EdgeS005G015082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 0 5 q11EdgeS005G015082F03LogH1 q11EdgeS005G015082F03LogH0 q11EdgeS005G015082F03LogH1_exact hBridge32
theorem q11EdgeS005G015082F03LogP0_exact : (q11EdgeS005G015082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082F03LogP0 := by
  have hBridge1 : q11EdgeS005G015082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082F03LogP1_exact : (q11EdgeS005G015082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082F03LogP1 := by
  have hBridge1 : q11EdgeS005G015082F03LogP1 = N3.frac (7460526570185157614289) (1406325528015397249456849) := by simp only [q11EdgeS005G015082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge10 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7460526570185157614289 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1 * 1406325528015397249456849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F03LogP0 * (q11EdgeS005G015082F03LogY ^ 2)) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7460526570185157614289 : Int) * 1406325528015397249456849 = (7460526570185157614289 : Int) * 1406325528015397249456849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F03LogP0 * (q11EdgeS005G015082F03LogY ^ 2)) = q11EdgeS005G015082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 0 q11EdgeS005G015082F03LogP0 q11EdgeS005G015082F03LogP1 q11EdgeS005G015082F03LogP0_exact hBridge19
theorem q11EdgeS005G015082F03LogP2_exact : (q11EdgeS005G015082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082F03LogP2 := by
  have hBridge1 : q11EdgeS005G015082F03LogP2 = N3.frac (55659456704438711502116075659589194096975521) (1977751490747785873944538841573380436825513008801) := by simp only [q11EdgeS005G015082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F03LogP1 = N3.frac (7460526570185157614289) (1406325528015397249456849) := by simp only [q11EdgeS005G015082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge10 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge9.trans hBridge8
  have hInt11 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1977751490747785873944538841573380436825513008801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7460526570185157614289 : Int) * (7460526570185157614289 : Int) * (1977751490747785873944538841573380436825513008801 : Int) = (55659456704438711502116075659589194096975521 : Int) * 1406325528015397249456849 * 1406325528015397249456849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F03LogP1 * (q11EdgeS005G015082F03LogY ^ 2)) = N3.frac (55659456704438711502116075659589194096975521) (1977751490747785873944538841573380436825513008801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1977751490747785873944538841573380436825513008801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1977751490747785873944538841573380436825513008801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55659456704438711502116075659589194096975521 : Int) * 1977751490747785873944538841573380436825513008801 = (55659456704438711502116075659589194096975521 : Int) * 1977751490747785873944538841573380436825513008801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F03LogP1 * (q11EdgeS005G015082F03LogY ^ 2)) = q11EdgeS005G015082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 1 q11EdgeS005G015082F03LogP1 q11EdgeS005G015082F03LogP2 q11EdgeS005G015082F03LogP1_exact hBridge19
theorem q11EdgeS005G015082F03LogP3_exact : (q11EdgeS005G015082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082F03LogP3 := by
  have hBridge1 : q11EdgeS005G015082F03LogP3 = N3.frac (415248855625535416314117351701044413989657588324893119178792819569) (2781362409509119017072693675188634499023075741564423444460546981006728049) := by simp only [q11EdgeS005G015082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F03LogP2 = N3.frac (55659456704438711502116075659589194096975521) (1977751490747785873944538841573380436825513008801) := by simp only [q11EdgeS005G015082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge10 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge9.trans hBridge8
  have hInt11 : (1977751490747785873944538841573380436825513008801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2781362409509119017072693675188634499023075741564423444460546981006728049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55659456704438711502116075659589194096975521 : Int) * (7460526570185157614289 : Int) * (2781362409509119017072693675188634499023075741564423444460546981006728049 : Int) = (415248855625535416314117351701044413989657588324893119178792819569 : Int) * 1977751490747785873944538841573380436825513008801 * 1406325528015397249456849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F03LogP2 * (q11EdgeS005G015082F03LogY ^ 2)) = N3.frac (415248855625535416314117351701044413989657588324893119178792819569) (2781362409509119017072693675188634499023075741564423444460546981006728049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2781362409509119017072693675188634499023075741564423444460546981006728049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2781362409509119017072693675188634499023075741564423444460546981006728049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (415248855625535416314117351701044413989657588324893119178792819569 : Int) * 2781362409509119017072693675188634499023075741564423444460546981006728049 = (415248855625535416314117351701044413989657588324893119178792819569 : Int) * 2781362409509119017072693675188634499023075741564423444460546981006728049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F03LogP2 * (q11EdgeS005G015082F03LogY ^ 2)) = q11EdgeS005G015082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 2 q11EdgeS005G015082F03LogP2 q11EdgeS005G015082F03LogP3 q11EdgeS005G015082F03LogP2_exact hBridge19
theorem q11EdgeS005G015082F03LogP4_exact : (q11EdgeS005G015082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082F03LogP4 := by
  have hBridge1 : q11EdgeS005G015082F03LogP4 = N3.frac (3097975120633287431331345502896674925991664282543941963417802920697797477644399673221441) (3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601) := by simp only [q11EdgeS005G015082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F03LogP3 = N3.frac (415248855625535416314117351701044413989657588324893119178792819569) (2781362409509119017072693675188634499023075741564423444460546981006728049) := by simp only [q11EdgeS005G015082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge10 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge9.trans hBridge8
  have hInt11 : (2781362409509119017072693675188634499023075741564423444460546981006728049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (415248855625535416314117351701044413989657588324893119178792819569 : Int) * (7460526570185157614289 : Int) * (3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601 : Int) = (3097975120633287431331345502896674925991664282543941963417802920697797477644399673221441 : Int) * 2781362409509119017072693675188634499023075741564423444460546981006728049 * 1406325528015397249456849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F03LogP3 * (q11EdgeS005G015082F03LogY ^ 2)) = N3.frac (3097975120633287431331345502896674925991664282543941963417802920697797477644399673221441) (3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3097975120633287431331345502896674925991664282543941963417802920697797477644399673221441 : Int) * 3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601 = (3097975120633287431331345502896674925991664282543941963417802920697797477644399673221441 : Int) * 3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F03LogP3 * (q11EdgeS005G015082F03LogY ^ 2)) = q11EdgeS005G015082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 3 q11EdgeS005G015082F03LogP3 q11EdgeS005G015082F03LogP4 q11EdgeS005G015082F03LogP3_exact hBridge19
theorem q11EdgeS005G015082F03LogP5_exact : (q11EdgeS005G015082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082F03LogP5 := by
  have hBridge1 : q11EdgeS005G015082F03LogP5 = N3.frac (23112525701257209790357690077835176094394332246606448406672935822645635923791405213865396929182663214762770449) (5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249) := by simp only [q11EdgeS005G015082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F03LogP4 = N3.frac (3097975120633287431331345502896674925991664282543941963417802920697797477644399673221441) (3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601) := by simp only [q11EdgeS005G015082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge10 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge9.trans hBridge8
  have hInt11 : (3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3097975120633287431331345502896674925991664282543941963417802920697797477644399673221441 : Int) * (7460526570185157614289 : Int) * (5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249 : Int) = (23112525701257209790357690077835176094394332246606448406672935822645635923791405213865396929182663214762770449 : Int) * 3911500959155089353348711455840251940885890036607280382729477615006854793783450162171679903457601 * 1406325528015397249456849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F03LogP4 * (q11EdgeS005G015082F03LogY ^ 2)) = N3.frac (23112525701257209790357690077835176094394332246606448406672935822645635923791405213865396929182663214762770449) (5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23112525701257209790357690077835176094394332246606448406672935822645635923791405213865396929182663214762770449 : Int) * 5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249 = (23112525701257209790357690077835176094394332246606448406672935822645635923791405213865396929182663214762770449 : Int) * 5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F03LogP4 * (q11EdgeS005G015082F03LogY ^ 2)) = q11EdgeS005G015082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 4 q11EdgeS005G015082F03LogP4 q11EdgeS005G015082F03LogP5 q11EdgeS005G015082F03LogP4_exact hBridge19
theorem q11EdgeS005G015082F03LogP6_exact : (q11EdgeS005G015082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082F03LogP6 := by
  have hBridge1 : q11EdgeS005G015082F03LogP6 = N3.frac (172431612098316756164065658322258103063634551706617459896502474608015500568816945303585817398845860016476753785120163751432989345761) (7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401) := by simp only [q11EdgeS005G015082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F03LogP5 = N3.frac (23112525701257209790357690077835176094394332246606448406672935822645635923791405213865396929182663214762770449) (5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249) := by simp only [q11EdgeS005G015082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge10 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge9.trans hBridge8
  have hInt11 : (5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23112525701257209790357690077835176094394332246606448406672935822645635923791405213865396929182663214762770449 : Int) * (7460526570185157614289 : Int) * (7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401 : Int) = (172431612098316756164065658322258103063634551706617459896502474608015500568816945303585817398845860016476753785120163751432989345761 : Int) * 5500843651716513824754120248333993504522104436727389501308114076688396293534607465882767406788222911298130435754350559249 * 1406325528015397249456849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F03LogP5 * (q11EdgeS005G015082F03LogY ^ 2)) = N3.frac (172431612098316756164065658322258103063634551706617459896502474608015500568816945303585817398845860016476753785120163751432989345761) (7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (172431612098316756164065658322258103063634551706617459896502474608015500568816945303585817398845860016476753785120163751432989345761 : Int) * 7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401 = (172431612098316756164065658322258103063634551706617459896502474608015500568816945303585817398845860016476753785120163751432989345761 : Int) * 7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F03LogP5 * (q11EdgeS005G015082F03LogY ^ 2)) = q11EdgeS005G015082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03LogY ^ 2) 5 q11EdgeS005G015082F03LogP5 q11EdgeS005G015082F03LogP6 q11EdgeS005G015082F03LogP5_exact hBridge19
def q11EdgeS005G015082F03LogPositive : QI := ⟨((3208944151267 : Rat) / 1099511627776), ((3208944151269 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082F03LogPositive_exact : logPos q11EdgeS005G015082F03LogArgument q11EdgeS005G015082F03LogK = q11EdgeS005G015082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082F03LogArgument q11EdgeS005G015082F03LogK q11EdgeS005G015082F03LogDown q11EdgeS005G015082F03LogUp q11EdgeS005G015082F03LogY q11EdgeS005G015082F03LogH0 q11EdgeS005G015082F03LogP6 q11EdgeS005G015082F03LogPositive
    q11EdgeS005G015082F03LogDown_exact q11EdgeS005G015082F03LogUp_exact q11EdgeS005G015082F03LogY_exact q11EdgeS005G015082F03LogH0_exact q11EdgeS005G015082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F03LogDown = N3.frac (636130153655) (549755813888) := by simp only [q11EdgeS005G015082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082F03LogUp = N3.frac (1272260307311) (1099511627776) := by simp only [q11EdgeS005G015082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082F03LogY = N3.frac (86374339767) (1185885967543) := by simp only [q11EdgeS005G015082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082F03LogH0 = N3.frac (2121581776530075891073672638637980445349696081202884022825739746506962755844883986406161778384587047413218868800334562828748) (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865) := by simp only [q11EdgeS005G015082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082F03LogP6 = N3.frac (172431612098316756164065658322258103063634551706617459896502474608015500568816945303585817398845860016476753785120163751432989345761) (7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401) := by simp only [q11EdgeS005G015082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (636130153655 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1185885967543 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1185885967543 ≤ (86374339767 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G015082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86374339767 : Int) * (2121581776530075891073672638637980445349696081202884022825739746506962755844883986406161778384587047413218868800334562828748 : Int) * (2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695 : Int) = (183250225209484241309892682918248335097336624448006326647846228297908852504560674590543226708559278029256705020895493213043688387221716 : Int) * 1185885967543 * 2117824805910857822530336295608587499241010208140044958003623919525032573010823874364865451613465820849780217765424965310865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogH0) = N3.frac (183250225209484241309892682918248335097336624448006326647846228297908852504560674590543226708559278029256705020895493213043688387221716) (2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (183250225209484241309892682918248335097336624448006326647846228297908852504560674590543226708559278029256705020895493213043688387221716 : Int) * (2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695 : Int) = (366500450418968482619785365836496670194673248896012653295692456595817705009121349181086453417118556058513410041790986426087376774443432 : Int) * 1 * 2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogH0)) = N3.frac (366500450418968482619785365836496670194673248896012653295692456595817705009121349181086453417118556058513410041790986426087376774443432) (2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9173986395246175334348558597674498780415091771390485401024318475442773024633147373804617834401546336096872369370771482614664736782437647143683211587191862743 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (86374339767 : Int) * (172431612098316756164065658322258103063634551706617459896502474608015500568816945303585817398845860016476753785120163751432989345761 : Int) * (9173986395246175334348558597674498780415091771390485401024318475442773024633147373804617834401546336096872369370771482614664736782437647143683211587191862743 : Int) = (14893666649951559305704298768023252572687274391028106183395001396749020987733576598878976355450332466724483349693172332788950354883251655177687 : Int) * 1185885967543 * 7735976853030372272845240990628513713160254324136434699052505470669139433420586771693571459027086230665519415931662204890373038309985404643346401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) = N3.frac (14893666649951559305704298768023252572687274391028106183395001396749020987733576598878976355450332466724483349693172332788950354883251655177687) (9173986395246175334348558597674498780415091771390485401024318475442773024633147373804617834401546336096872369370771482614664736782437647143683211587191862743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1185885967543 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (86374339767 : Int) * (86374339767 : Int) * (1406325528015397249456849 : Int) = (7460526570185157614289 : Int) * 1185885967543 * 1185885967543 := by decide +kernel
  have hBridge36 : (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) = N3.frac (7460526570185157614289) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G015082F03LogY ^ 2) = (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogY) := pow_two q11EdgeS005G015082F03LogY
  have hBridge38 : (q11EdgeS005G015082F03LogY ^ 2) = N3.frac (7460526570185157614289) (1406325528015397249456849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1406325528015397249456849 - (7460526570185157614289 : Int) * 1) * (1406325528015397249456849 : Int) = (1398865001445212091842560 : Int) * 1 * 1406325528015397249456849 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2)) = N3.frac (1398865001445212091842560) (1406325528015397249456849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9173986395246175334348558597674498780415091771390485401024318475442773024633147373804617834401546336096872369370771482614664736782437647143683211587191862743 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1406325528015397249456849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9125318595442500081748609771855428695629428373266853913824493239886620122524663930832691046068200376943562144927696759529551484382831076088589307762096209920 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1398865001445212091842560 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (14893666649951559305704298768023252572687274391028106183395001396749020987733576598878976355450332466724483349693172332788950354883251655177687 : Int) * 1406325528015397249456849 * (9125318595442500081748609771855428695629428373266853913824493239886620122524663930832691046068200376943562144927696759529551484382831076088589307762096209920 : Int) = (14893666649951559305704298768023252572687274391028106183395001396749020987733576598878976355450332466724483349693172332788950354883251655177687 : Int) * 9173986395246175334348558597674498780415091771390485401024318475442773024633147373804617834401546336096872369370771482614664736782437647143683211587191862743 * (1398865001445212091842560 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) / ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2))) = N3.frac (14893666649951559305704298768023252572687274391028106183395001396749020987733576598878976355450332466724483349693172332788950354883251655177687) (9125318595442500081748609771855428695629428373266853913824493239886620122524663930832691046068200376943562144927696759529551484382831076088589307762096209920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (9125318595442500081748609771855428695629428373266853913824493239886620122524663930832691046068200376943562144927696759529551484382831076088589307762096209920 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4562659297721250040874304885927714347814714186633426956912246619943310061262331965416345523034100188471781072463848379764775742191415538044294653881048104960 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (14893666649951559305704298768023252572687274391028106183395001396749020987733576598878976355450332466724483349693172332788950354883251655177687 : Int) * (4562659297721250040874304885927714347814714186633426956912246619943310061262331965416345523034100188471781072463848379764775742191415538044294653881048104960 : Int) = (14893666649951559305704298768023252572687274391028106183395001396749020987733576598878976355450332466724483349693172332788950354883251655177687 : Int) * 1 * 9125318595442500081748609771855428695629428373266853913824493239886620122524663930832691046068200376943562144927696759529551484382831076088589307762096209920 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) / ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2)))) = N3.frac (14893666649951559305704298768023252572687274391028106183395001396749020987733576598878976355450332466724483349693172332788950354883251655177687) (4562659297721250040874304885927714347814714186633426956912246619943310061262331965416345523034100188471781072463848379764775742191415538044294653881048104960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G015082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G015082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G015082F03LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G015082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1272260307311 : Int) * 549755813888 - (636130153655 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G015082F03LogUp - q11EdgeS005G015082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1272260307310 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (636130153655 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1272260307310 : Int) = (1 : Int) * 1099511627776 * (636130153655 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G015082F03LogUp - q11EdgeS005G015082F03LogDown) / q11EdgeS005G015082F03LogDown) = N3.frac (1) (1272260307310) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4562659297721250040874304885927714347814714186633426956912246619943310061262331965416345523034100188471781072463848379764775742191415538044294653881048104960 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((366500450418968482619785365836496670194673248896012653295692456595817705009121349181086453417118556058513410041790986426087376774443432 : Int) * 4562659297721250040874304885927714347814714186633426956912246619943310061262331965416345523034100188471781072463848379764775742191415538044294653881048104960 - (14893666649951559305704298768023252572687274391028106183395001396749020987733576598878976355450332466724483349693172332788950354883251655177687 : Int) * 2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695) * (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 : Int) = (51268465310498976092784347941524877348970989109821950858919151747589747741709612291646555146058078706974287036946286464544766221149533227296914779323688324693 : Int) * 2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695 * 4562659297721250040874304885927714347814714186633426956912246619943310061262331965416345523034100188471781072463848379764775742191415538044294653881048104960 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) / ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2))))) = N3.frac (51268465310498976092784347941524877348970989109821950858919151747589747741709612291646555146058078706974287036946286464544766221149533227296914779323688324693) (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G015082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((51268465310498976092784347941524877348970989109821950858919151747589747741709612291646555146058078706974287036946286464544766221149533227296914779323688324693 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920) * (33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000 : Int) = (97784762302055280861472184417362321278605587661776295480376194211408820615923615060954734524260430536289605918074644763961877554487683404961544802753119839183483835599834181 : Int) * 351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) / ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2))))) + ((q11EdgeS005G015082F03LogK : Rat) * L2.lo)) = N3.frac (97784762302055280861472184417362321278605587661776295480376194211408820615923615060954734524260430536289605918074644763961877554487683404961544802753119839183483835599834181) (33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4562659297721250040874304885927714347814714186633426956912246619943310061262331965416345523034100188471781072463848379764775742191415538044294653881048104960 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((366500450418968482619785365836496670194673248896012653295692456595817705009121349181086453417118556058513410041790986426087376774443432 : Int) * 4562659297721250040874304885927714347814714186633426956912246619943310061262331965416345523034100188471781072463848379764775742191415538044294653881048104960 + (14893666649951559305704298768023252572687274391028106183395001396749020987733576598878976355450332466724483349693172332788950354883251655177687 : Int) * 2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695) * (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 : Int) = (51268465310501269717448440481657955810981264690718144699175370075941990571924711640878666116854306069333026388146162034980618969688782725651566800078585688491 : Int) * 2511498719044163814280498042386960248557000168824897029465646353506241221853531658862742340691648565406002316003652222400242352295254695 * 4562659297721250040874304885927714347814714186633426956912246619943310061262331965416345523034100188471781072463848379764775742191415538044294653881048104960 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) / ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2))))) = N3.frac (51268465310501269717448440481657955810981264690718144699175370075941990571924711640878666116854306069333026388146162034980618969688782725651566800078585688491) (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1272260307310 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((51268465310501269717448440481657955810981264690718144699175370075941990571924711640878666116854306069333026388146162034980618969688782725651566800078585688491 : Int) * 1272260307310 + (1 : Int) * 351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920) * (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 : Int) = (51268465310777411921921799226285190546664951501454895980249787010140326557686272241960214890663358406130341475730010915859619128710011769506471874024581329323 : Int) * 351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 * 1272260307310 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) / ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2))))) + ((q11EdgeS005G015082F03LogUp - q11EdgeS005G015082F03LogDown) / q11EdgeS005G015082F03LogDown)) = N3.frac (51268465310777411921921799226285190546664951501454895980249787010140326557686272241960214890663358406130341475730010915859619128710011769506471874024581329323) (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G015082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((51268465310777411921921799226285190546664951501454895980249787010140326557686272241960214890663358406130341475730010915859619128710011769506471874024581329323 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920) * (33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000 : Int) = (97784762302081834571507770807710608690322358625111206935574250168443282049210819031792918808801949505301321698321210326149469248163615702017467122479667937780785581338375099 : Int) * 351324765924536253147321476216434004781732992370773875682242989735634874717199561337058605273625714512327142579716325241887732148738996429410688348840704081920 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) / ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2))))) + ((q11EdgeS005G015082F03LogUp - q11EdgeS005G015082F03LogDown) / q11EdgeS005G015082F03LogDown)) + ((q11EdgeS005G015082F03LogK : Rat) * L2.hi)) = N3.frac (97784762302081834571507770807710608690322358625111206935574250168443282049210819031792918808801949505301321698321210326149469248163615702017467122479667937780785581338375099) (33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3208944151267 : Int) * 33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000 ≤ (97784762302055280861472184417362321278605587661776295480376194211408820615923615060954734524260430536289605918074644763961877554487683404961544802753119839183483835599834181 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (97784762302055280861472184417362321278605587661776295480376194211408820615923615060954734524260430536289605918074644763961877554487683404961544802753119839183483835599834181 : Int) * 1099511627776 < ((3208944151267 : Int)+1) * 33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) / ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2))))) + ((q11EdgeS005G015082F03LogK : Rat) * L2.lo))) = N3.frac (3208944151267) 1099511627776 := root129_rdn_cert (3208944151267 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3208944151269 : Int)-1) * 33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000 < (97784762302081834571507770807710608690322358625111206935574250168443282049210819031792918808801949505301321698321210326149469248163615702017467122479667937780785581338375099 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (97784762302081834571507770807710608690322358625111206935574250168443282049210819031792918808801949505301321698321210326149469248163615702017467122479667937780785581338375099 : Int) * 1099511627776 ≤ (3208944151269 : Int) * 33504940597966790499431750890391731718228625523641002243255900357783782455177265294748173262941905451996530778857834362210057463525676386776989779361792000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) / ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2))))) + ((q11EdgeS005G015082F03LogUp - q11EdgeS005G015082F03LogDown) / q11EdgeS005G015082F03LogDown)) + ((q11EdgeS005G015082F03LogK : Rat) * L2.hi))) = N3.frac (3208944151269) 1099511627776 := root129_rup_cert (3208944151269 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G015082F03LogPositive.lo = N3.frac (3208944151267) (1099511627776) := by simp only [q11EdgeS005G015082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G015082F03LogPositive.hi = N3.frac (3208944151269) (1099511627776) := by simp only [q11EdgeS005G015082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3208944151267 : Int) * 1099511627776 = (3208944151267 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) / ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2))))) + ((q11EdgeS005G015082F03LogK : Rat) * L2.lo))) = q11EdgeS005G015082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3208944151269 : Int) * 1099511627776 = (3208944151269 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082F03LogY * q11EdgeS005G015082F03LogP6) / ((1 : Rat) - (q11EdgeS005G015082F03LogY ^ 2))))) + ((q11EdgeS005G015082F03LogUp - q11EdgeS005G015082F03LogDown) / q11EdgeS005G015082F03LogDown)) + ((q11EdgeS005G015082F03LogK : Rat) * L2.hi))) = q11EdgeS005G015082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G015082F03LogValue : QI := ⟨((3208944151267 : Rat) / 1099511627776), ((3208944151269 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082F03LogValue_exact : logI q11EdgeS005G015082F03LogArgument = q11EdgeS005G015082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082F03LogArgument q11EdgeS005G015082F03LogK q11EdgeS005G015082F03LogPositive q11EdgeS005G015082F03LogValue q11EdgeS005G015082F03LogK_exact q11EdgeS005G015082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F03LogArgument = N3.frac (2824058974643522355191775767379990841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (2824058974643522355191775767379990841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082F03LogPositive.lo = N3.frac (3208944151267) (1099511627776) := by simp only [q11EdgeS005G015082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082F03LogPositive.hi = N3.frac (3208944151269) (1099511627776) := by simp only [q11EdgeS005G015082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082F03LogValue.lo = N3.frac (3208944151267) (1099511627776) := by simp only [q11EdgeS005G015082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082F03LogValue.hi = N3.frac (3208944151269) (1099511627776) := by simp only [q11EdgeS005G015082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3208944151267 : Int) * 1099511627776 = (3208944151267 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082F03LogPositive.lo = q11EdgeS005G015082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3208944151269 : Int) * 1099511627776 = (3208944151269 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082F03LogPositive.hi = q11EdgeS005G015082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082F03AtanMagnitude : Rat := ((1627876056437155029 : Rat) / 417227179750000000)
def q11EdgeS005G015082F03AtanReduced : Rat := ((417227179750000000 : Rat) / 1627876056437155029)
def q11EdgeS005G015082F03AtanRatio : Rat := ((41032662562844971 : Rat) / 6928731405498620116)
def q11EdgeS005G015082F03AtanDown : Rat := ((3255710675 : Rat) / 549755813888)
def q11EdgeS005G015082F03AtanUp : Rat := ((6511421351 : Rat) / 1099511627776)
def q11EdgeS005G015082F03AtanIndex : Nat := 1
theorem q11EdgeS005G015082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082F03AtanArgument = q11EdgeS005G015082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082F03AtanArgument = N3.frac (1627876056437155029) (417227179750000000) := by simp only [q11EdgeS005G015082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 417227179750000000 ≤ (1627876056437155029 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G015082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082F03AtanMagnitude = N3.frac (1627876056437155029) (417227179750000000) := by simp only [q11EdgeS005G015082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1627876056437155029 : Int) * 417227179750000000 = (1627876056437155029 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082F03AtanArgument = q11EdgeS005G015082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082F03AtanMagnitude = q11EdgeS005G015082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G015082F03AtanMagnitude = N3.frac (1627876056437155029) (417227179750000000) := by simp only [q11EdgeS005G015082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 417227179750000000 < (1627876056437155029 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1627876056437155029 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1627876056437155029 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 417227179750000000 * (1627876056437155029 : Int) = (417227179750000000 : Int) * 1 * (1627876056437155029 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G015082F03AtanMagnitude) = N3.frac (417227179750000000) (1627876056437155029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G015082F03AtanReduced = N3.frac (417227179750000000) (1627876056437155029) := by simp only [q11EdgeS005G015082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1627876056437155029 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1627876056437155029 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (417227179750000000 : Int) * 1627876056437155029 = (417227179750000000 : Int) * 1627876056437155029 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G015082F03AtanMagnitude) = q11EdgeS005G015082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G015082F03AtanIndex_exact : atIdx q11EdgeS005G015082F03AtanReduced = q11EdgeS005G015082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G015082F03AtanReduced = N3.frac (417227179750000000) (1627876056437155029) := by simp only [q11EdgeS005G015082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1627876056437155029 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1627876056437155029 ≤ (417227179750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1627876056437155029 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (417227179750000000 : Int) * 8 < (3 : Int) * 1627876056437155029 := by decide +kernel
  have hBridge25 : q11EdgeS005G015082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G015082F03AtanIndex]
theorem q11EdgeS005G015082F03AtanRatio_exact : (q11EdgeS005G015082F03AtanReduced - (q11EdgeS005G015082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082F03AtanReduced * ((q11EdgeS005G015082F03AtanIndex : Rat) / 4)) = q11EdgeS005G015082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G015082F03AtanReduced = N3.frac (417227179750000000) (1627876056437155029) := by simp only [q11EdgeS005G015082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G015082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G015082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G015082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1627876056437155029 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6511504225748620116 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((417227179750000000 : Int) * 4 - (1 : Int) * 1627876056437155029) * (6511504225748620116 : Int) = (41032662562844971 : Int) * 1627876056437155029 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082F03AtanReduced - ((q11EdgeS005G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (41032662562844971) (6511504225748620116) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1627876056437155029 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1627876056437155029 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (417227179750000000 : Int) * (1 : Int) * (1627876056437155029 : Int) = (104306794937500000 : Int) * 1627876056437155029 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F03AtanReduced * ((q11EdgeS005G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (104306794937500000) (1627876056437155029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1627876056437155029 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1627876056437155029 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1627876056437155029 + (104306794937500000 : Int) * 1) * (1627876056437155029 : Int) = (1732182851374655029 : Int) * 1 * 1627876056437155029 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082F03AtanReduced * ((q11EdgeS005G015082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1732182851374655029) (1627876056437155029) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6511504225748620116 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1627876056437155029 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6928731405498620116 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1732182851374655029 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (41032662562844971 : Int) * 1627876056437155029 * (6928731405498620116 : Int) = (41032662562844971 : Int) * 6511504225748620116 * (1732182851374655029 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082F03AtanReduced - ((q11EdgeS005G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082F03AtanReduced * ((q11EdgeS005G015082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (41032662562844971) (6928731405498620116) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082F03AtanRatio = N3.frac (41032662562844971) (6928731405498620116) := by simp only [q11EdgeS005G015082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6928731405498620116 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6928731405498620116 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (41032662562844971 : Int) * 6928731405498620116 = (41032662562844971 : Int) * 6928731405498620116 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082F03AtanReduced - ((q11EdgeS005G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082F03AtanReduced * ((q11EdgeS005G015082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082F03AtanDown_exact : rdn q11EdgeS005G015082F03AtanRatio = q11EdgeS005G015082F03AtanDown := by
  have hBridge1 : q11EdgeS005G015082F03AtanRatio = N3.frac (41032662562844971) (6928731405498620116) := by simp only [q11EdgeS005G015082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6928731405498620116 : Nat) := by decide +kernel
  have hInt3 : (6511421350 : Int) * 6928731405498620116 ≤ (41032662562844971 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (41032662562844971 : Int) * 1099511627776 < ((6511421350 : Int)+1) * 6928731405498620116 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082F03AtanRatio) = N3.frac (6511421350) 1099511627776 := root129_rdn_cert (6511421350 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6511421350 : Int) * 549755813888 = (3255710675 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082F03AtanRatio) = q11EdgeS005G015082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082F03AtanUp_exact : rup q11EdgeS005G015082F03AtanRatio = q11EdgeS005G015082F03AtanUp := by
  have hBridge1 : q11EdgeS005G015082F03AtanRatio = N3.frac (41032662562844971) (6928731405498620116) := by simp only [q11EdgeS005G015082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6928731405498620116 : Nat) := by decide +kernel
  have hInt3 : ((6511421351 : Int)-1) * 6928731405498620116 < (41032662562844971 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (41032662562844971 : Int) * 1099511627776 ≤ (6511421351 : Int) * 6928731405498620116 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082F03AtanRatio) = N3.frac (6511421351) 1099511627776 := root129_rup_cert (6511421351 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082F03AtanUp = N3.frac (6511421351) (1099511627776) := by simp only [q11EdgeS005G015082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6511421351 : Int) * 1099511627776 = (6511421351 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082F03AtanRatio) = q11EdgeS005G015082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082F03AtanH0 : Rat := ((249648192791551314973352027635412679185558879433370969503169522288868831717405397899592974145035650253835791587985925551 : Rat) / (99 * 2 ^ 390))
def q11EdgeS005G015082F03AtanH1 : Rat := ((275336285030450550543935655050460463337206291531991341493335175640587084750008684665401062026793 : Rat) / (99 * 2 ^ 312))
def q11EdgeS005G015082F03AtanH2 : Rat := ((2733023088702578558263218948367652656578196815322836345019142948740668091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS005G015082F03AtanH3 : Rat := ((9042794714848294806668933543637273038006537749039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G015082F03AtanH4 : Rat := ((3324450607072236449841359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G015082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082F03AtanP1 : Rat := ((10599651999308955625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G015082F03AtanP2 : Rat := ((112352622506454340217362542328219140625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G015082F03AtanP3 : Rat := ((1190898699778143112394063633512848008152447259103759765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G015082F03AtanP4 : Rat := ((12623111784077830349897461835326815957977988788589982586338741772613525390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G015082F03AtanP5 : Rat := ((133800592059601012230568131912244632594533532364534460575082445259929160287246956729888916015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G015082F03AtanP6 : Rat := ((1418239713133271841977309016313647333757697898416408370814201802590228654738918320280905114738793432712554931640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G015082F03AtanH6_exact : hsum (-q11EdgeS005G015082F03AtanDown ^ 2) 6 0 = q11EdgeS005G015082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge8 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (-10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082F03AtanH5_exact : hsum (-q11EdgeS005G015082F03AtanDown ^ 2) 5 1 = q11EdgeS005G015082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge8 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (-10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10599651999308955625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH6)) = q11EdgeS005G015082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F03AtanDown ^ 2) 5 0 q11EdgeS005G015082F03AtanH6 q11EdgeS005G015082F03AtanH5 q11EdgeS005G015082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dced8b1ab29b446c : q11EdgeS005G015082F03AtanH4 = N3.frac (3324450607072236449841359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanH4_exact : hsum (-q11EdgeS005G015082F03AtanDown ^ 2) 4 2 = q11EdgeS005G015082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge8 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (-10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F03AtanH4 = N3.frac (3324450607072236449841359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dced8b1ab29b446c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10599651999308955625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-10599651999308955625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH5) = N3.frac (-10599651999308955625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-10599651999308955625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324450607072236449841359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH5)) = N3.frac (3324450607072236449841359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324450607072236449841359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324450607072236449841359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH5)) = q11EdgeS005G015082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F03AtanDown ^ 2) 4 1 q11EdgeS005G015082F03AtanH5 q11EdgeS005G015082F03AtanH4 q11EdgeS005G015082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_97d26f64cd1dcb20 : q11EdgeS005G015082F03AtanH3 = N3.frac (9042794714848294806668933543637273038006537749039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanH3_exact : hsum (-q11EdgeS005G015082F03AtanDown ^ 2) 3 3 = q11EdgeS005G015082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge8 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (-10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F03AtanH3 = N3.frac (9042794714848294806668933543637273038006537749039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_97d26f64cd1dcb20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F03AtanH4 = N3.frac (3324450607072236449841359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dced8b1ab29b446c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10599651999308955625 : Int) * (3324450607072236449841359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-35238019523857102338051256389735159220694375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH4) = N3.frac (-35238019523857102338051256389735159220694375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-35238019523857102338051256389735159220694375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042794714848294806668933543637273038006537749039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH4)) = N3.frac (9042794714848294806668933543637273038006537749039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042794714848294806668933543637273038006537749039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042794714848294806668933543637273038006537749039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH4)) = q11EdgeS005G015082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F03AtanDown ^ 2) 3 2 q11EdgeS005G015082F03AtanH4 q11EdgeS005G015082F03AtanH3 q11EdgeS005G015082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_52e268d70a0528ad : q11EdgeS005G015082F03AtanH2 = N3.frac (2733023088702578558263218948367652656578196815322836345019142948740668091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanH2_exact : hsum (-q11EdgeS005G015082F03AtanDown ^ 2) 2 4 = q11EdgeS005G015082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge8 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (-10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F03AtanH2 = N3.frac (2733023088702578558263218948367652656578196815322836345019142948740668091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_52e268d70a0528ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F03AtanH3 = N3.frac (9042794714848294806668933543637273038006537749039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_97d26f64cd1dcb20
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10599651999308955625 : Int) * (9042794714848294806668933543637273038006537749039 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-13692925296940312188874618809884518488467531327346165043328776770625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH3) = N3.frac (-13692925296940312188874618809884518488467531327346165043328776770625) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-13692925296940312188874618809884518488467531327346165043328776770625 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2733023088702578558263218948367652656578196815322836345019142948740668091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH3)) = N3.frac (2733023088702578558263218948367652656578196815322836345019142948740668091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2733023088702578558263218948367652656578196815322836345019142948740668091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2733023088702578558263218948367652656578196815322836345019142948740668091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH3)) = q11EdgeS005G015082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F03AtanDown ^ 2) 2 3 q11EdgeS005G015082F03AtanH3 q11EdgeS005G015082F03AtanH2 q11EdgeS005G015082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_626427ec4c01dec0 : q11EdgeS005G015082F03AtanH1 = N3.frac (275336285030450550543935655050460463337206291531991341493335175640587084750008684665401062026793) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanH1_exact : hsum (-q11EdgeS005G015082F03AtanDown ^ 2) 1 5 = q11EdgeS005G015082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge8 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (-10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F03AtanH1 = N3.frac (275336285030450550543935655050460463337206291531991341493335175640587084750008684665401062026793) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_626427ec4c01dec0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F03AtanH2 = N3.frac (2733023088702578558263218948367652656578196815322836345019142948740668091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_52e268d70a0528ad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10599651999308955625 : Int) * (2733023088702578558263218948367652656578196815322836345019142948740668091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-5793818729264764797611760458363935798588303045929632650656617745926776402011235996394492375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH2) = N3.frac (-5793818729264764797611760458363935798588303045929632650656617745926776402011235996394492375) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-5793818729264764797611760458363935798588303045929632650656617745926776402011235996394492375 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (275336285030450550543935655050460463337206291531991341493335175640587084750008684665401062026793 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH2)) = N3.frac (275336285030450550543935655050460463337206291531991341493335175640587084750008684665401062026793) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (275336285030450550543935655050460463337206291531991341493335175640587084750008684665401062026793 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (275336285030450550543935655050460463337206291531991341493335175640587084750008684665401062026793 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH2)) = q11EdgeS005G015082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F03AtanDown ^ 2) 1 4 q11EdgeS005G015082F03AtanH2 q11EdgeS005G015082F03AtanH1 q11EdgeS005G015082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f0c3ffff29b6d106 : q11EdgeS005G015082F03AtanH0 = N3.frac (249648192791551314973352027635412679185558879433370969503169522288868831717405397899592974145035650253835791587985925551) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanH0_exact : hsum (-q11EdgeS005G015082F03AtanDown ^ 2) 0 6 = q11EdgeS005G015082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge8 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (-10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F03AtanH0 = N3.frac (249648192791551314973352027635412679185558879433370969503169522288868831717405397899592974145035650253835791587985925551) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f0c3ffff29b6d106
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F03AtanH1 = N3.frac (275336285030450550543935655050460463337206291531991341493335175640587084750008684665401062026793) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_626427ec4c01dec0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10599651999308955625 : Int) * (275336285030450550543935655050460463337206291531991341493335175640587084750008684665401062026793 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-2918468804105315647970439097257883426348584298100584950864720432061426800928534327816845915175246315003358598060625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH1) = N3.frac (-2918468804105315647970439097257883426348584298100584950864720432061426800928534327816845915175246315003358598060625) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-2918468804105315647970439097257883426348584298100584950864720432061426800928534327816845915175246315003358598060625 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (249648192791551314973352027635412679185558879433370969503169522288868831717405397899592974145035650253835791587985925551 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH1)) = N3.frac (249648192791551314973352027635412679185558879433370969503169522288868831717405397899592974145035650253835791587985925551) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (249648192791551314973352027635412679185558879433370969503169522288868831717405397899592974145035650253835791587985925551 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (249648192791551314973352027635412679185558879433370969503169522288868831717405397899592974145035650253835791587985925551 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082F03AtanDown ^ 2)) * q11EdgeS005G015082F03AtanH1)) = q11EdgeS005G015082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F03AtanDown ^ 2) 0 5 q11EdgeS005G015082F03AtanH1 q11EdgeS005G015082F03AtanH0 q11EdgeS005G015082F03AtanH1_exact hBridge33
theorem q11EdgeS005G015082F03AtanP0_exact : (q11EdgeS005G015082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G015082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fc538d09272ea45f : q11EdgeS005G015082F03AtanP1 = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanP1_exact : (q11EdgeS005G015082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G015082F03AtanP1 = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc538d09272ea45f
  have hBridge2 : q11EdgeS005G015082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge10 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10599651999308955625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F03AtanP0 * (q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10599651999308955625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (10599651999308955625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F03AtanP0 * (q11EdgeS005G015082F03AtanDown ^ 2)) = q11EdgeS005G015082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03AtanDown ^ 2) 0 q11EdgeS005G015082F03AtanP0 q11EdgeS005G015082F03AtanP1 q11EdgeS005G015082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8261fe0e82413ec8 : q11EdgeS005G015082F03AtanP2 = N3.frac (112352622506454340217362542328219140625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanP2_exact : (q11EdgeS005G015082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G015082F03AtanP2 = N3.frac (112352622506454340217362542328219140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8261fe0e82413ec8
  have hBridge2 : q11EdgeS005G015082F03AtanP1 = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc538d09272ea45f
  have hBridge3 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge10 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10599651999308955625 : Int) * (10599651999308955625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (112352622506454340217362542328219140625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F03AtanP1 * (q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (112352622506454340217362542328219140625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112352622506454340217362542328219140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (112352622506454340217362542328219140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F03AtanP1 * (q11EdgeS005G015082F03AtanDown ^ 2)) = q11EdgeS005G015082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03AtanDown ^ 2) 1 q11EdgeS005G015082F03AtanP1 q11EdgeS005G015082F03AtanP2 q11EdgeS005G015082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8db592b8a79dd719 : q11EdgeS005G015082F03AtanP3 = N3.frac (1190898699778143112394063633512848008152447259103759765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanP3_exact : (q11EdgeS005G015082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G015082F03AtanP3 = N3.frac (1190898699778143112394063633512848008152447259103759765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8db592b8a79dd719
  have hBridge2 : q11EdgeS005G015082F03AtanP2 = N3.frac (112352622506454340217362542328219140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8261fe0e82413ec8
  have hBridge3 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge10 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112352622506454340217362542328219140625 : Int) * (10599651999308955625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1190898699778143112394063633512848008152447259103759765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F03AtanP2 * (q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (1190898699778143112394063633512848008152447259103759765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1190898699778143112394063633512848008152447259103759765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1190898699778143112394063633512848008152447259103759765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F03AtanP2 * (q11EdgeS005G015082F03AtanDown ^ 2)) = q11EdgeS005G015082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03AtanDown ^ 2) 2 q11EdgeS005G015082F03AtanP2 q11EdgeS005G015082F03AtanP3 q11EdgeS005G015082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_84119ca21293c090 : q11EdgeS005G015082F03AtanP4 = N3.frac (12623111784077830349897461835326815957977988788589982586338741772613525390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanP4_exact : (q11EdgeS005G015082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G015082F03AtanP4 = N3.frac (12623111784077830349897461835326815957977988788589982586338741772613525390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_84119ca21293c090
  have hBridge2 : q11EdgeS005G015082F03AtanP3 = N3.frac (1190898699778143112394063633512848008152447259103759765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8db592b8a79dd719
  have hBridge3 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge10 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1190898699778143112394063633512848008152447259103759765625 : Int) * (10599651999308955625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (12623111784077830349897461835326815957977988788589982586338741772613525390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F03AtanP3 * (q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (12623111784077830349897461835326815957977988788589982586338741772613525390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12623111784077830349897461835326815957977988788589982586338741772613525390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (12623111784077830349897461835326815957977988788589982586338741772613525390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F03AtanP3 * (q11EdgeS005G015082F03AtanDown ^ 2)) = q11EdgeS005G015082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03AtanDown ^ 2) 3 q11EdgeS005G015082F03AtanP3 q11EdgeS005G015082F03AtanP4 q11EdgeS005G015082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b9c9a110990b40b9 : q11EdgeS005G015082F03AtanP5 = N3.frac (133800592059601012230568131912244632594533532364534460575082445259929160287246956729888916015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanP5_exact : (q11EdgeS005G015082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G015082F03AtanP5 = N3.frac (133800592059601012230568131912244632594533532364534460575082445259929160287246956729888916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b9c9a110990b40b9
  have hBridge2 : q11EdgeS005G015082F03AtanP4 = N3.frac (12623111784077830349897461835326815957977988788589982586338741772613525390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_84119ca21293c090
  have hBridge3 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge10 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12623111784077830349897461835326815957977988788589982586338741772613525390625 : Int) * (10599651999308955625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (133800592059601012230568131912244632594533532364534460575082445259929160287246956729888916015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F03AtanP4 * (q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (133800592059601012230568131912244632594533532364534460575082445259929160287246956729888916015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133800592059601012230568131912244632594533532364534460575082445259929160287246956729888916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (133800592059601012230568131912244632594533532364534460575082445259929160287246956729888916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F03AtanP4 * (q11EdgeS005G015082F03AtanDown ^ 2)) = q11EdgeS005G015082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03AtanDown ^ 2) 4 q11EdgeS005G015082F03AtanP4 q11EdgeS005G015082F03AtanP5 q11EdgeS005G015082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9dc44f072bd2a430 : q11EdgeS005G015082F03AtanP6 = N3.frac (1418239713133271841977309016313647333757697898416408370814201802590228654738918320280905114738793432712554931640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanP6_exact : (q11EdgeS005G015082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G015082F03AtanP6 = N3.frac (1418239713133271841977309016313647333757697898416408370814201802590228654738918320280905114738793432712554931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9dc44f072bd2a430
  have hBridge2 : q11EdgeS005G015082F03AtanP5 = N3.frac (133800592059601012230568131912244632594533532364534460575082445259929160287246956729888916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b9c9a110990b40b9
  have hBridge3 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3255710675 : Int) * (3255710675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10599651999308955625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F03AtanDown ^ 2) = (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanDown) := pow_two q11EdgeS005G015082F03AtanDown
  have hBridge10 : (q11EdgeS005G015082F03AtanDown ^ 2) = N3.frac (10599651999308955625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133800592059601012230568131912244632594533532364534460575082445259929160287246956729888916015625 : Int) * (10599651999308955625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1418239713133271841977309016313647333757697898416408370814201802590228654738918320280905114738793432712554931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F03AtanP5 * (q11EdgeS005G015082F03AtanDown ^ 2)) = N3.frac (1418239713133271841977309016313647333757697898416408370814201802590228654738918320280905114738793432712554931640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1418239713133271841977309016313647333757697898416408370814201802590228654738918320280905114738793432712554931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1418239713133271841977309016313647333757697898416408370814201802590228654738918320280905114738793432712554931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F03AtanP5 * (q11EdgeS005G015082F03AtanDown ^ 2)) = q11EdgeS005G015082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F03AtanDown ^ 2) 5 q11EdgeS005G015082F03AtanP5 q11EdgeS005G015082F03AtanP6 q11EdgeS005G015082F03AtanP5_exact hBridge19
def q11EdgeS005G015082F03AtanSeries : QI := ⟨((3193428847674875609756708819585877430326030300797269281288952791371560341910168174281446454343642531364078827882325024082916947426233645426242276448257975 : Rat) / (1287 * 2 ^ 507)), ((3193428848165316330491167072671519143049214743972920892825184734966270182823743174497432352239269770563954143313612162079135618696349851448984771954751561 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS005G015082F03AtanShifted : QI := ⟨((64514644364992150096470604706634058358116413599828261654681765452760139228949580620056646720821093908029536667577089222687425253261851384897755390097557623690525970727971 : Rat) / (613689422607421875 * 2 ^ 507)), ((64514644365226010456526980593289102611904489084566055748488677603996010774376051364115901983226808026103179436098439812659461428447527805938429277090574600151968086817757 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS005G015082F03AtanPositive : QI := ⟨((339387646693306650850200290400457382755866032921780319772712883617275912254793550557769664906070892718293389097625281839304636218380947630150852460817749621100210340430883 : Rat) / (613689422607421875 * 2 ^ 507)), ((339387646693540511211542327210074565250226305409636131477879298427586925518989856504081033265392139109357378731632300962679135516879664154764787642114524684982195002604509 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS005G015082F03AtanValue : QI := ⟨((725620296141 : Rat) / 549755813888), ((362810148071 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5b8c2e5af4361e18 : q11EdgeS005G015082F03AtanSeries.lo = N3.frac (3193428847674875609756708819585877430326030300797269281288952791371560341910168174281446454343642531364078827882325024082916947426233645426242276448257975) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae7931c9922185b6 : q11EdgeS005G015082F03AtanSeries.hi = N3.frac (3193428848165316330491167072671519143049214743972920892825184734966270182823743174497432352239269770563954143313612162079135618696349851448984771954751561) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanSeries_exact : atser q11EdgeS005G015082F03AtanRatio = q11EdgeS005G015082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082F03AtanRatio q11EdgeS005G015082F03AtanDown q11EdgeS005G015082F03AtanUp q11EdgeS005G015082F03AtanH0 q11EdgeS005G015082F03AtanP6 q11EdgeS005G015082F03AtanSeries
    q11EdgeS005G015082F03AtanDown_exact q11EdgeS005G015082F03AtanUp_exact q11EdgeS005G015082F03AtanH0_exact q11EdgeS005G015082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F03AtanDown = N3.frac (3255710675) (549755813888) := by simp only [q11EdgeS005G015082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082F03AtanUp = N3.frac (6511421351) (1099511627776) := by simp only [q11EdgeS005G015082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082F03AtanH0 = N3.frac (249648192791551314973352027635412679185558879433370969503169522288868831717405397899592974145035650253835791587985925551) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f0c3ffff29b6d106
  have hBridge7 : q11EdgeS005G015082F03AtanP6 = N3.frac (1418239713133271841977309016313647333757697898416408370814201802590228654738918320280905114738793432712554931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9dc44f072bd2a430
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (3255710675 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G015082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (3255710675 : Int) * (249648192791551314973352027635412679185558879433370969503169522288868831717405397899592974145035650253835791587985925551 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (812782286265911665969029536905508067654774349612263816646568460050520689097135337244327424078991564786979646370080979566145956925 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanH0) = N3.frac (812782286265911665969029536905508067654774349612263816646568460050520689097135337244327424078991564786979646370080979566145956925) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3255710675 : Int) * (1418239713133271841977309016313647333757697898416408370814201802590228654738918320280905114738793432712554931640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4617378173756930833602438072186090772700224911299366328019155250297250081924385713291611780717189615502159297466278076171875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanP6) = N3.frac (4617378173756930833602438072186090772700224911299366328019155250297250081924385713291611780717189615502159297466278076171875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4617378173756930833602438072186090772700224911299366328019155250297250081924385713291611780717189615502159297466278076171875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4617378173756930833602438072186090772700224911299366328019155250297250081924385713291611780717189615502159297466278076171875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanP6) / (13 : Rat)) = N3.frac (4617378173756930833602438072186090772700224911299366328019155250297250081924385713291611780717189615502159297466278076171875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((812782286265911665969029536905508067654774349612263816646568460050520689097135337244327424078991564786979646370080979566145956925 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4617378173756930833602438072186090772700224911299366328019155250297250081924385713291611780717189615502159297466278076171875 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (3193428847674875609756708819585877430326030300797269281288952791371560341910168174281446454343642531364078827882325024082916947426233645426242276448257975 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanH0) - ((q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanP6) / (13 : Rat))) = N3.frac (3193428847674875609756708819585877430326030300797269281288952791371560341910168174281446454343642531364078827882325024082916947426233645426242276448257975) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((812782286265911665969029536905508067654774349612263816646568460050520689097135337244327424078991564786979646370080979566145956925 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4617378173756930833602438072186090772700224911299366328019155250297250081924385713291611780717189615502159297466278076171875 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (3193428847674875609756708820500118308729902605850552019581798764366204874347442707229239193902498047585107199114064156664920491295661186324565335530289225 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanH0) + ((q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanP6) / (13 : Rat))) = N3.frac (3193428847674875609756708820500118308729902605850552019581798764366204874347442707229239193902498047585107199114064156664920491295661186324565335530289225) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((6511421351 : Int) * 549755813888 - (3255710675 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G015082F03AtanUp - q11EdgeS005G015082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((3193428847674875609756708820500118308729902605850552019581798764366204874347442707229239193902498047585107199114064156664920491295661186324565335530289225 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (3193428848165316330491167072671519143049214743972920892825184734966270182823743174497432352239269770563954143313612162079135618696349851448984771954751561 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanH0) + ((q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G015082F03AtanUp - q11EdgeS005G015082F03AtanDown)) = N3.frac (3193428848165316330491167072671519143049214743972920892825184734966270182823743174497432352239269770563954143313612162079135618696349851448984771954751561) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G015082F03AtanSeries.lo = N3.frac (3193428847674875609756708819585877430326030300797269281288952791371560341910168174281446454343642531364078827882325024082916947426233645426242276448257975) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b8c2e5af4361e18
  have hBridge52 : q11EdgeS005G015082F03AtanSeries.hi = N3.frac (3193428848165316330491167072671519143049214743972920892825184734966270182823743174497432352239269770563954143313612162079135618696349851448984771954751561) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae7931c9922185b6
  have hInt53 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (3193428847674875609756708819585877430326030300797269281288952791371560341910168174281446454343642531364078827882325024082916947426233645426242276448257975 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (3193428847674875609756708819585877430326030300797269281288952791371560341910168174281446454343642531364078827882325024082916947426233645426242276448257975 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanH0) - ((q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanP6) / (13 : Rat))) = q11EdgeS005G015082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (3193428848165316330491167072671519143049214743972920892825184734966270182823743174497432352239269770563954143313612162079135618696349851448984771954751561 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (3193428848165316330491167072671519143049214743972920892825184734966270182823743174497432352239269770563954143313612162079135618696349851448984771954751561 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanH0) + ((q11EdgeS005G015082F03AtanDown * q11EdgeS005G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G015082F03AtanUp - q11EdgeS005G015082F03AtanDown)) = q11EdgeS005G015082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_40ddea81928f5e2b : q11EdgeS005G015082F03AtanShifted.lo = N3.frac (64514644364992150096470604706634058358116413599828261654681765452760139228949580620056646720821093908029536667577089222687425253261851384897755390097557623690525970727971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd88c1666936c12e : q11EdgeS005G015082F03AtanShifted.hi = N3.frac (64514644365226010456526980593289102611904489084566055748488677603996010774376051364115901983226808026103179436098439812659461428447527805938429277090574600151968086817757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanShifted_exact : atanS q11EdgeS005G015082F03AtanReduced = q11EdgeS005G015082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082F03AtanReduced q11EdgeS005G015082F03AtanRatio q11EdgeS005G015082F03AtanIndex q11EdgeS005G015082F03AtanSeries q11EdgeS005G015082F03AtanShifted
    q11EdgeS005G015082F03AtanIndex_exact q11EdgeS005G015082F03AtanRatio_exact q11EdgeS005G015082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082F03AtanSeries.lo = N3.frac (3193428847674875609756708819585877430326030300797269281288952791371560341910168174281446454343642531364078827882325024082916947426233645426242276448257975) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b8c2e5af4361e18
  have hBridge9 : q11EdgeS005G015082F03AtanSeries.hi = N3.frac (3193428848165316330491167072671519143049214743972920892825184734966270182823743174497432352239269770563954143313612162079135618696349851448984771954751561) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae7931c9922185b6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (3193428847674875609756708819585877430326030300797269281288952791371560341910168174281446454343642531364078827882325024082916947426233645426242276448257975 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (64514644364992150096470604706634058358116413599828261654681765452760139228949580620056646720821093908029536667577089222687425253261851384897755390097557623690525970727971 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G015082F03AtanSeries.lo) = N3.frac (64514644364992150096470604706634058358116413599828261654681765452760139228949580620056646720821093908029536667577089222687425253261851384897755390097557623690525970727971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (3193428848165316330491167072671519143049214743972920892825184734966270182823743174497432352239269770563954143313612162079135618696349851448984771954751561 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (64514644365226010456526980593289102611904489084566055748488677603996010774376051364115901983226808026103179436098439812659461428447527805938429277090574600151968086817757 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G015082F03AtanSeries.hi) = N3.frac (64514644365226010456526980593289102611904489084566055748488677603996010774376051364115901983226808026103179436098439812659461428447527805938429277090574600151968086817757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082F03AtanShifted.lo = N3.frac (64514644364992150096470604706634058358116413599828261654681765452760139228949580620056646720821093908029536667577089222687425253261851384897755390097557623690525970727971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40ddea81928f5e2b
  have hBridge21 : q11EdgeS005G015082F03AtanShifted.hi = N3.frac (64514644365226010456526980593289102611904489084566055748488677603996010774376051364115901983226808026103179436098439812659461428447527805938429277090574600151968086817757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd88c1666936c12e
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (64514644364992150096470604706634058358116413599828261654681765452760139228949580620056646720821093908029536667577089222687425253261851384897755390097557623690525970727971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (64514644364992150096470604706634058358116413599828261654681765452760139228949580620056646720821093908029536667577089222687425253261851384897755390097557623690525970727971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G015082F03AtanSeries.lo) = q11EdgeS005G015082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (64514644365226010456526980593289102611904489084566055748488677603996010774376051364115901983226808026103179436098439812659461428447527805938429277090574600151968086817757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (64514644365226010456526980593289102611904489084566055748488677603996010774376051364115901983226808026103179436098439812659461428447527805938429277090574600151968086817757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G015082F03AtanSeries.hi) = q11EdgeS005G015082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_755b910a40f623c9 : q11EdgeS005G015082F03AtanPositive.lo = N3.frac (339387646693306650850200290400457382755866032921780319772712883617275912254793550557769664906070892718293389097625281839304636218380947630150852460817749621100210340430883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c529633f7a19f81a : q11EdgeS005G015082F03AtanPositive.hi = N3.frac (339387646693540511211542327210074565250226305409636131477879298427586925518989856504081033265392139109357378731632300962679135516879664154764787642114524684982195002604509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F03AtanPositive_exact : atanP q11EdgeS005G015082F03AtanMagnitude = q11EdgeS005G015082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082F03AtanMagnitude q11EdgeS005G015082F03AtanReduced q11EdgeS005G015082F03AtanShifted q11EdgeS005G015082F03AtanPositive
    q11EdgeS005G015082F03AtanReduced_exact q11EdgeS005G015082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F03AtanMagnitude = N3.frac (1627876056437155029) (417227179750000000) := by simp only [q11EdgeS005G015082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 417227179750000000 < (1627876056437155029 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G015082F03AtanShifted.lo = N3.frac (64514644364992150096470604706634058358116413599828261654681765452760139228949580620056646720821093908029536667577089222687425253261851384897755390097557623690525970727971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40ddea81928f5e2b
  have hBridge24 : q11EdgeS005G015082F03AtanShifted.hi = N3.frac (64514644365226010456526980593289102611904489084566055748488677603996010774376051364115901983226808026103179436098439812659461428447527805938429277090574600151968086817757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd88c1666936c12e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (64514644365226010456526980593289102611904489084566055748488677603996010774376051364115901983226808026103179436098439812659461428447527805938429277090574600151968086817757 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (339387646693306650850200290400457382755866032921780319772712883617275912254793550557769664906070892718293389097625281839304636218380947630150852460817749621100210340430883 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082F03AtanShifted.hi) = N3.frac (339387646693306650850200290400457382755866032921780319772712883617275912254793550557769664906070892718293389097625281839304636218380947630150852460817749621100210340430883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (64514644364992150096470604706634058358116413599828261654681765452760139228949580620056646720821093908029536667577089222687425253261851384897755390097557623690525970727971 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (339387646693540511211542327210074565250226305409636131477879298427586925518989856504081033265392139109357378731632300962679135516879664154764787642114524684982195002604509 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082F03AtanShifted.lo) = N3.frac (339387646693540511211542327210074565250226305409636131477879298427586925518989856504081033265392139109357378731632300962679135516879664154764787642114524684982195002604509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G015082F03AtanPositive.lo = N3.frac (339387646693306650850200290400457382755866032921780319772712883617275912254793550557769664906070892718293389097625281839304636218380947630150852460817749621100210340430883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_755b910a40f623c9
  have hBridge46 : q11EdgeS005G015082F03AtanPositive.hi = N3.frac (339387646693540511211542327210074565250226305409636131477879298427586925518989856504081033265392139109357378731632300962679135516879664154764787642114524684982195002604509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c529633f7a19f81a
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (339387646693306650850200290400457382755866032921780319772712883617275912254793550557769664906070892718293389097625281839304636218380947630150852460817749621100210340430883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (339387646693306650850200290400457382755866032921780319772712883617275912254793550557769664906070892718293389097625281839304636218380947630150852460817749621100210340430883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082F03AtanShifted.hi) = q11EdgeS005G015082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (339387646693540511211542327210074565250226305409636131477879298427586925518989856504081033265392139109357378731632300962679135516879664154764787642114524684982195002604509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (339387646693540511211542327210074565250226305409636131477879298427586925518989856504081033265392139109357378731632300962679135516879664154764787642114524684982195002604509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082F03AtanShifted.lo) = q11EdgeS005G015082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G015082F03AtanValue_exact : atanI q11EdgeS005G015082F03AtanArgument = q11EdgeS005G015082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082F03AtanArgument q11EdgeS005G015082F03AtanMagnitude q11EdgeS005G015082F03AtanPositive q11EdgeS005G015082F03AtanValue
    q11EdgeS005G015082F03AtanMagnitude_exact q11EdgeS005G015082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F03AtanArgument = N3.frac (1627876056437155029) (417227179750000000) := by simp only [q11EdgeS005G015082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 417227179750000000 ≤ (1627876056437155029 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G015082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082F03AtanPositive.lo = N3.frac (339387646693306650850200290400457382755866032921780319772712883617275912254793550557769664906070892718293389097625281839304636218380947630150852460817749621100210340430883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_755b910a40f623c9
  have hBridge10 : q11EdgeS005G015082F03AtanPositive.hi = N3.frac (339387646693540511211542327210074565250226305409636131477879298427586925518989856504081033265392139109357378731632300962679135516879664154764787642114524684982195002604509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c529633f7a19f81a
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1451240592282 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (339387646693306650850200290400457382755866032921780319772712883617275912254793550557769664906070892718293389097625281839304636218380947630150852460817749621100210340430883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 144324698399299356439347997804628633381766619052717943139907067434138596640537717739312197600052908573721010488942759669200818765433767129290900184523507423147272551006208 rfl
  have hInt13 : (339387646693306650850200290400457382755866032921780319772712883617275912254793550557769664906070892718293389097625281839304636218380947630150852460817749621100210340430883 : Int) * 1099511627776 < ((1451240592282 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 112807486193128291675091402818974888890133912762310400614059973016284022742568736858757175497080798106771614173665261045451440095317850354817609032244492576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS005G015082F03AtanPositive.lo) = N3.frac (1451240592282) 1099511627776 := root129_rdn_cert (1451240592282 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1451240592284 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (339387646693540511211542327210074565250226305409636131477879298427586925518989856504081033265392139109357378731632300962679135516879664154764787642114524684982195002604509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 144324700378338144762406732973940254019118807166968536437036489920123468692351950832488906442851904957076467577391032695842478929739590805753211995962848891136250147241983 rfl
  have hInt17 : (339387646693540511211542327210074565250226305409636131477879298427586925518989856504081033265392139109357378731632300962679135516879664154764787642114524684982195002604509 : Int) * 1099511627776 ≤ (1451240592284 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112807484214089503352032667649663268252781724648059807316930550530299150690754503765580466654281801723416157085216988018809779931012026678355297220805151108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS005G015082F03AtanPositive.hi) = N3.frac (1451240592284) 1099511627776 := root129_rup_cert (1451240592284 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G015082F03AtanValue.lo = N3.frac (725620296141) (549755813888) := by simp only [q11EdgeS005G015082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G015082F03AtanValue.hi = N3.frac (362810148071) (274877906944) := by simp only [q11EdgeS005G015082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1451240592282 : Int) * 549755813888 = (725620296141 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G015082F03AtanPositive.lo) = q11EdgeS005G015082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1451240592284 : Int) * 274877906944 = (362810148071 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G015082F03AtanPositive.hi) = q11EdgeS005G015082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G015082F03 : EV := ⟨⟨((3655025053345 : Rat) / 1099511627776), ((456878131669 : Rat) / 137438953472)⟩, ⟨((3208944151267 : Rat) / 2199023255552), ((3208944151269 : Rat) / 2199023255552)⟩, ⟨((725620296141 : Rat) / 549755813888), ((362810148071 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G015082F03AtU_exact : edge q11EdgeS005G015082F03U q11EdgeS005G015082Y = q11EdgeS005G015082F03 := by
  refine q11Edge082_exact q11EdgeS005G015082F03U q11EdgeS005G015082Y q11EdgeS005G015082F03LogArgument q11EdgeS005G015082F03AtanArgument q11EdgeS005G015082F03LogValue q11EdgeS005G015082F03AtanValue q11EdgeS005G015082F03
    q11EdgeS005G015082F03LogArgument_exact q11EdgeS005G015082F03AtanArgument_exact q11EdgeS005G015082F03LogValue_exact q11EdgeS005G015082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F03U = N3.frac (1627876056437155029) (390560945858605000) := by simp only [q11EdgeS005G015082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (390560945858605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 390560945858605000 ≤ (1627876056437155029 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G015082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082F03LogValue.lo = N3.frac (3208944151267) (1099511627776) := by simp only [q11EdgeS005G015082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082F03LogValue.hi = N3.frac (3208944151269) (1099511627776) := by simp only [q11EdgeS005G015082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3208944151267 : Int) * (2199023255552 : Int) = (3208944151267 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.lo) = N3.frac (3208944151267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3208944151269 : Int) * (2199023255552 : Int) = (3208944151269 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.hi) = N3.frac (3208944151269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082F03AtanValue.lo = N3.frac (725620296141) (549755813888) := by simp only [q11EdgeS005G015082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082F03AtanValue.hi = N3.frac (362810148071) (274877906944) := by simp only [q11EdgeS005G015082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3208944151267 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1009920895715 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.lo) - (1 : Rat)) = N3.frac (1009920895715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (171770520530691595794644992000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1627876056437155029 : Int) * (1009920895715 : Int) * (171770520530691595794644992000 : Int) = (328805209006002699698799360147 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.lo) - (1 : Rat))) = N3.frac (328805209006002699698799360147) (171770520530691595794644992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (725620296141 : Int) * (2683914383292056184291328 : Int) = (3784356371603365479309375 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082F03AtanValue.lo) = N3.frac (3784356371603365479309375) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171770520530691595794644992000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (171770520530691595794644992000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((328805209006002699698799360147 : Int) * 2683914383292056184291328 + (3784356371603365479309375 : Int) * 171770520530691595794644992000) * (171770520530691595794644992000 : Int) = (571004016788618090374599360147 : Int) * 171770520530691595794644992000 * 2683914383292056184291328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F03AtanValue.lo)) = N3.frac (571004016788618090374599360147) (171770520530691595794644992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3208944151269 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1009920895717 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.hi) - (1 : Rat)) = N3.frac (1009920895717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1627876056437155029 : Int) * (1009920895717 : Int) * (858852602653457978973224960000 : Int) = (1644026045033269250606871110793 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.hi) - (1 : Rat))) = N3.frac (1644026045033269250606871110793) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (362810148071 : Int) * (1341957191646028092145664 : Int) = (1892178185804290409528125 : Int) * 78112189171721 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082F03AtanValue.hi) = N3.frac (1892178185804290409528125) (1341957191646028092145664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1644026045033269250606871110793 : Int) * 1341957191646028092145664 + (1892178185804290409528125 : Int) * 858852602653457978973224960000) * (858852602653457978973224960000 : Int) = (2855020083948015112704871110793 : Int) * 858852602653457978973224960000 * 1341957191646028092145664 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F03AtanValue.hi)) = N3.frac (2855020083948015112704871110793) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171770520530691595794644992000 : Nat) := by decide +kernel
  have hInt79 : (3655025053345 : Int) * 171770520530691595794644992000 ≤ (571004016788618090374599360147 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (571004016788618090374599360147 : Int) * 1099511627776 < ((3655025053345 : Int)+1) * 171770520530691595794644992000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F03AtanValue.lo))) = N3.frac (3655025053345) 1099511627776 := root129_rdn_cert (3655025053345 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (858852602653457978973224960000 : Nat) := by decide +kernel
  have hInt83 : ((3655025053352 : Int)-1) * 858852602653457978973224960000 < (2855020083948015112704871110793 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2855020083948015112704871110793 : Int) * 1099511627776 ≤ (3655025053352 : Int) * 858852602653457978973224960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F03AtanValue.hi))) = N3.frac (3655025053352) 1099511627776 := root129_rup_cert (3655025053352 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082F03.g.lo = N3.frac (3655025053345) (1099511627776) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3655025053345 : Int) * 1099511627776 = (3655025053345 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F03AtanValue.lo))) = q11EdgeS005G015082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082F03.g.hi = N3.frac (456878131669) (137438953472) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3655025053352 : Int) * 137438953472 = (456878131669 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F03AtanValue.hi))) = q11EdgeS005G015082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082F03.l.lo = N3.frac (3208944151267) (2199023255552) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3208944151267 : Int) * 2199023255552 = (3208944151267 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.lo) = q11EdgeS005G015082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082F03.l.hi = N3.frac (3208944151269) (2199023255552) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3208944151269 : Int) * 2199023255552 = (3208944151269 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F03LogValue.hi) = q11EdgeS005G015082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082F03.a.lo = N3.frac (725620296141) (549755813888) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (725620296141 : Int) * 549755813888 = (725620296141 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082F03AtanValue.lo = q11EdgeS005G015082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082F03.a.hi = N3.frac (362810148071) (274877906944) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (362810148071 : Int) * 274877906944 = (362810148071 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082F03AtanValue.hi = q11EdgeS005G015082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082F03_exact : edge (q11EdgeS005G015082X + frequencyEdge 3) q11EdgeS005G015082Y = q11EdgeS005G015082F03 := by
  rw [q11EdgeS005G015082F03U_exact]
  exact q11EdgeS005G015082F03AtU_exact

end Li2Lean.P0.Q11Data
end
