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

def q11EdgeS005G015082P04U : Rat := ((-32007963461916221 : Rat) / 390560945858605000)
def q11EdgeS005G015082P04LogArgument : Rat := ((175103029247118173897602241222920841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082P04AtanArgument : Rat := ((-32007963461916221 : Rat) / 417227179750000000)
theorem q11EdgeS005G015082P04U_exact : q11EdgeS005G015082X - pinnedEdge 4 = q11EdgeS005G015082P04U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 32 - (24 : Int) * 390560945858605000) * (390560945858605000 : Int) = (-32007963461916221 : Int) * 390560945858605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X - pinnedEdge 4) = N3.frac (-32007963461916221) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082P04U = N3.frac (-32007963461916221) (390560945858605000) := by simp only [q11EdgeS005G015082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-32007963461916221 : Int) * 390560945858605000 = (-32007963461916221 : Int) * 390560945858605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X - pinnedEdge 4) = q11EdgeS005G015082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082P04LogArgument_exact : q11EdgeS005G015082P04U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082P04LogArgument := by
  have hBridge1 : q11EdgeS005G015082P04U = N3.frac (-32007963461916221) (390560945858605000) := by simp only [q11EdgeS005G015082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-32007963461916221 : Int) * (-32007963461916221 : Int) * (152537852429968186100652546025000000 : Int) = (1024509724979363835102241222920841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P04U * q11EdgeS005G015082P04U) = N3.frac (1024509724979363835102241222920841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04U ^ 2) = (q11EdgeS005G015082P04U * q11EdgeS005G015082P04U) := pow_two q11EdgeS005G015082P04U
  have hBridge8 : (q11EdgeS005G015082P04U ^ 2) = N3.frac (1024509724979363835102241222920841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1024509724979363835102241222920841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (175103029247118173897602241222920841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082P04U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (175103029247118173897602241222920841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082P04LogArgument = N3.frac (175103029247118173897602241222920841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (175103029247118173897602241222920841 : Int) * 152537852429968186100652546025000000 = (175103029247118173897602241222920841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082P04U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082P04AtanArgument_exact : q11EdgeS005G015082P04U / q11EdgeS005G015082Y = q11EdgeS005G015082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G015082P04U = N3.frac (-32007963461916221) (390560945858605000) := by simp only [q11EdgeS005G015082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-32007963461916221 : Int) * 78112189171721 * (417227179750000000 : Int) = (-32007963461916221 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P04U / q11EdgeS005G015082Y) = N3.frac (-32007963461916221) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082P04AtanArgument = N3.frac (-32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-32007963461916221 : Int) * 417227179750000000 = (-32007963461916221 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P04U / q11EdgeS005G015082Y) = q11EdgeS005G015082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082P04LogK : Int := 0
def q11EdgeS005G015082P04LogDown : Rat := ((631082100767 : Rat) / 549755813888)
def q11EdgeS005G015082P04LogUp : Rat := ((1262164201535 : Rat) / 1099511627776)
def q11EdgeS005G015082P04LogY : Rat := ((81326286879 : Rat) / 1180837914655)
theorem q11EdgeS005G015082P04LogK_exact : logRed q11EdgeS005G015082P04LogArgument = q11EdgeS005G015082P04LogK := by
  have hBridge1 : q11EdgeS005G015082P04LogArgument = N3.frac (175103029247118173897602241222920841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-48256708061012222819039244240359239 : Int) * 175103029247118173897602241222920841 + (55395402704102623504791091284203148 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082P04LogArgument.num = (175103029247118173897602241222920841 : Int) ∧ q11EdgeS005G015082P04LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (-48256708061012222819039244240359239) (55395402704102623504791091284203148) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 117 ≤ 175103029247118173897602241222920841 := by decide +kernel
  have hInt6 : (175103029247118173897602241222920841 : Nat) < 2 ^ (117 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 175103029247118173897602241222920841 = 117 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 152537852429968186100652546025000000 := by decide +kernel
  have hInt9 : (152537852429968186100652546025000000 : Nat) < 2 ^ (116 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 152537852429968186100652546025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (305075704859936372201305092050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (175103029247118173897602241222920841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (175103029247118173897602241222920841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P04LogArgument / pow2z (1 : Int)) = N3.frac (175103029247118173897602241222920841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (305075704859936372201305092050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (175103029247118173897602241222920841 : Int) * 3 ≤ (4 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (305075704859936372201305092050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (175103029247118173897602241222920841 : Int) * 3 < (2 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G015082P04LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (117 : Int) - 116 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 175103029247118173897602241222920841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G015082P04LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G015082P04LogDown_exact : rdn (q11EdgeS005G015082P04LogArgument / pow2z q11EdgeS005G015082P04LogK) = q11EdgeS005G015082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P04LogArgument = N3.frac (175103029247118173897602241222920841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (175103029247118173897602241222920841 : Int) * 1 * (152537852429968186100652546025000000 : Int) = (175103029247118173897602241222920841 : Int) * 152537852429968186100652546025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P04LogArgument / pow2z q11EdgeS005G015082P04LogK) = N3.frac (175103029247118173897602241222920841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152537852429968186100652546025000000 : Nat) := by decide +kernel
  have hInt17 : (1262164201534 : Int) * 152537852429968186100652546025000000 ≤ (175103029247118173897602241222920841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (175103029247118173897602241222920841 : Int) * 1099511627776 < ((1262164201534 : Int)+1) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082P04LogArgument / pow2z q11EdgeS005G015082P04LogK)) = N3.frac (1262164201534) 1099511627776 := root129_rdn_cert (1262164201534 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P04LogDown = N3.frac (631082100767) (549755813888) := by simp only [q11EdgeS005G015082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1262164201534 : Int) * 549755813888 = (631082100767 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082P04LogArgument / pow2z q11EdgeS005G015082P04LogK)) = q11EdgeS005G015082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P04LogUp_exact : rup (q11EdgeS005G015082P04LogArgument / pow2z q11EdgeS005G015082P04LogK) = q11EdgeS005G015082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P04LogArgument = N3.frac (175103029247118173897602241222920841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (175103029247118173897602241222920841 : Int) * 1 * (152537852429968186100652546025000000 : Int) = (175103029247118173897602241222920841 : Int) * 152537852429968186100652546025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P04LogArgument / pow2z q11EdgeS005G015082P04LogK) = N3.frac (175103029247118173897602241222920841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152537852429968186100652546025000000 : Nat) := by decide +kernel
  have hInt17 : ((1262164201535 : Int)-1) * 152537852429968186100652546025000000 < (175103029247118173897602241222920841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (175103029247118173897602241222920841 : Int) * 1099511627776 ≤ (1262164201535 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082P04LogArgument / pow2z q11EdgeS005G015082P04LogK)) = N3.frac (1262164201535) 1099511627776 := root129_rup_cert (1262164201535 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P04LogUp = N3.frac (1262164201535) (1099511627776) := by simp only [q11EdgeS005G015082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1262164201535 : Int) * 1099511627776 = (1262164201535 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082P04LogArgument / pow2z q11EdgeS005G015082P04LogK)) = q11EdgeS005G015082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P04LogY_exact : logCoordinate q11EdgeS005G015082P04LogDown = q11EdgeS005G015082P04LogY := by
  have hBridge1 : q11EdgeS005G015082P04LogDown = N3.frac (631082100767) (549755813888) := by simp only [q11EdgeS005G015082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((631082100767 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (81326286879 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082P04LogDown - (1 : Rat)) = N3.frac (81326286879) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((631082100767 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1180837914655 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P04LogDown + (1 : Rat)) = N3.frac (1180837914655) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81326286879 : Int) * 549755813888 * (1180837914655 : Int) = (81326286879 : Int) * 549755813888 * (1180837914655 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082P04LogDown - (1 : Rat)) / (q11EdgeS005G015082P04LogDown + (1 : Rat))) = N3.frac (81326286879) (1180837914655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082P04LogDown = ((q11EdgeS005G015082P04LogDown - (1 : Rat)) / (q11EdgeS005G015082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082P04LogDown = N3.frac (81326286879) (1180837914655) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (81326286879 : Int) * 1180837914655 = (81326286879 : Int) * 1180837914655 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082P04LogDown = q11EdgeS005G015082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082P04LogH0 : Rat := ((58074256209980131060676049142945351147372770249984328774949826156295237688030961085967923629583828584073011383486040940676 : Rat) / 57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875)
def q11EdgeS005G015082P04LogH1 : Rat := ((41701668296159229849035572378471626234594315033968155539641996435632319365889307025272813621970283 : Rat) / 124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625)
def q11EdgeS005G015082P04LogH2 : Rat := ((5984650361236522557373581353870354798300078737500790110406770946508785696 : Rat) / 29821838916556204345024961639029593356828383251590067646266954062060796875)
def q11EdgeS005G015082P04LogH3 : Rat := ((3066629187918003352967357458070886163129531638481 : Rat) / 21387195618528783943996423653691014396324043956875)
def q11EdgeS005G015082P04LogH4 : Rat := ((15397685671992188369505044 : Rat) / 138043439887990137313133475)
def q11EdgeS005G015082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P04LogP1 : Rat := ((6613964937525407560641 : Rat) / 1394378180686769063769025)
def q11EdgeS005G015082P04LogP2 : Rat := ((43744532194815468336704603594012726092330881 : Rat) / 1944290510775343994908765786699183126938549450625)
def q11EdgeS005G015082P04LogP3 : Rat := ((289324802144960868716057643303206292925386579465201557324044454721 : Rat) / 2711076265141473122274996512639053941529853022871824331478814005641890625)
def q11EdgeS005G015082P04LogP4 : Rat := ((1913584096943247015452989316180763377120538901653135170317756023132998642108203586236161 : Rat) / 3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625)
def q11EdgeS005G015082P04LogP5 : Rat := ((12656378122188856191592330788062234478394921874660458847540080637668710167535564262285261287305806433554539201 : Rat) / 5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625)
def q11EdgeS005G015082P04LogP6 : Rat := ((83708841136220753299056397197487672866855837098447824517168644472917250361409570517482684895784882797089397769855209829430219187841 : Rat) / 7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625)
theorem q11EdgeS005G015082P04LogH6_exact : hsum (q11EdgeS005G015082P04LogY ^ 2) 6 0 = q11EdgeS005G015082P04LogH6 := by
  have hBridge1 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge8 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082P04LogH5_exact : hsum (q11EdgeS005G015082P04LogY ^ 2) 5 1 = q11EdgeS005G015082P04LogH5 := by
  have hBridge1 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge8 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6613964937525407560641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1394378180686769063769025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH6)) = q11EdgeS005G015082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 5 0 q11EdgeS005G015082P04LogH6 q11EdgeS005G015082P04LogH5 q11EdgeS005G015082P04LogH6_exact hBridge32
theorem q11EdgeS005G015082P04LogH4_exact : hsum (q11EdgeS005G015082P04LogY ^ 2) 4 2 = q11EdgeS005G015082P04LogH4 := by
  have hBridge1 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge8 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P04LogH4 = N3.frac (15397685671992188369505044) (138043439887990137313133475) := by simp only [q11EdgeS005G015082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15338159987554459701459275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6613964937525407560641 : Int) * (1 : Int) * (15338159987554459701459275 : Int) = (6613964937525407560641 : Int) * 1394378180686769063769025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH5) = N3.frac (6613964937525407560641) (15338159987554459701459275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15338159987554459701459275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (138043439887990137313133475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15338159987554459701459275 + (6613964937525407560641 : Int) * 9) * (138043439887990137313133475 : Int) = (15397685671992188369505044 : Int) * 9 * 15338159987554459701459275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH5)) = N3.frac (15397685671992188369505044) (138043439887990137313133475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138043439887990137313133475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (138043439887990137313133475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15397685671992188369505044 : Int) * 138043439887990137313133475 = (15397685671992188369505044 : Int) * 138043439887990137313133475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH5)) = q11EdgeS005G015082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 4 1 q11EdgeS005G015082P04LogH5 q11EdgeS005G015082P04LogH4 q11EdgeS005G015082P04LogH5_exact hBridge32
theorem q11EdgeS005G015082P04LogH3_exact : hsum (q11EdgeS005G015082P04LogY ^ 2) 3 3 = q11EdgeS005G015082P04LogH3 := by
  have hBridge1 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge8 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P04LogH3 = N3.frac (3066629187918003352967357458070886163129531638481) (21387195618528783943996423653691014396324043956875) := by simp only [q11EdgeS005G015082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P04LogH4 = N3.frac (15397685671992188369505044) (138043439887990137313133475) := by simp only [q11EdgeS005G015082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (138043439887990137313133475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21387195618528783943996423653691014396324043956875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6613964937525407560641 : Int) * (15397685671992188369505044 : Int) * (21387195618528783943996423653691014396324043956875 : Int) = (11315528128177075253582650400741249368953930356 : Int) * 1394378180686769063769025 * 138043439887990137313133475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH4) = N3.frac (11315528128177075253582650400741249368953930356) (21387195618528783943996423653691014396324043956875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21387195618528783943996423653691014396324043956875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21387195618528783943996423653691014396324043956875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21387195618528783943996423653691014396324043956875 + (11315528128177075253582650400741249368953930356 : Int) * 7) * (21387195618528783943996423653691014396324043956875 : Int) = (3066629187918003352967357458070886163129531638481 : Int) * 7 * 21387195618528783943996423653691014396324043956875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH4)) = N3.frac (3066629187918003352967357458070886163129531638481) (21387195618528783943996423653691014396324043956875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21387195618528783943996423653691014396324043956875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21387195618528783943996423653691014396324043956875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3066629187918003352967357458070886163129531638481 : Int) * 21387195618528783943996423653691014396324043956875 = (3066629187918003352967357458070886163129531638481 : Int) * 21387195618528783943996423653691014396324043956875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH4)) = q11EdgeS005G015082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 3 2 q11EdgeS005G015082P04LogH4 q11EdgeS005G015082P04LogH3 q11EdgeS005G015082P04LogH4_exact hBridge32
theorem q11EdgeS005G015082P04LogH2_exact : hsum (q11EdgeS005G015082P04LogY ^ 2) 2 4 = q11EdgeS005G015082P04LogH2 := by
  have hBridge1 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge8 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P04LogH2 = N3.frac (5984650361236522557373581353870354798300078737500790110406770946508785696) (29821838916556204345024961639029593356828383251590067646266954062060796875) := by simp only [q11EdgeS005G015082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P04LogH3 = N3.frac (3066629187918003352967357458070886163129531638481) (21387195618528783943996423653691014396324043956875) := by simp only [q11EdgeS005G015082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21387195618528783943996423653691014396324043956875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29821838916556204345024961639029593356828383251590067646266954062060796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6613964937525407560641 : Int) * (3066629187918003352967357458070886163129531638481 : Int) * (29821838916556204345024961639029593356828383251590067646266954062060796875 : Int) = (20282577925281688368589026064436126934402087182776581153380134096626321 : Int) * 1394378180686769063769025 * 21387195618528783943996423653691014396324043956875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH3) = N3.frac (20282577925281688368589026064436126934402087182776581153380134096626321) (29821838916556204345024961639029593356828383251590067646266954062060796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29821838916556204345024961639029593356828383251590067646266954062060796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29821838916556204345024961639029593356828383251590067646266954062060796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29821838916556204345024961639029593356828383251590067646266954062060796875 + (20282577925281688368589026064436126934402087182776581153380134096626321 : Int) * 5) * (29821838916556204345024961639029593356828383251590067646266954062060796875 : Int) = (5984650361236522557373581353870354798300078737500790110406770946508785696 : Int) * 5 * 29821838916556204345024961639029593356828383251590067646266954062060796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH3)) = N3.frac (5984650361236522557373581353870354798300078737500790110406770946508785696) (29821838916556204345024961639029593356828383251590067646266954062060796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29821838916556204345024961639029593356828383251590067646266954062060796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29821838916556204345024961639029593356828383251590067646266954062060796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5984650361236522557373581353870354798300078737500790110406770946508785696 : Int) * 29821838916556204345024961639029593356828383251590067646266954062060796875 = (5984650361236522557373581353870354798300078737500790110406770946508785696 : Int) * 29821838916556204345024961639029593356828383251590067646266954062060796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH3)) = q11EdgeS005G015082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 2 3 q11EdgeS005G015082P04LogH3 q11EdgeS005G015082P04LogH2 q11EdgeS005G015082P04LogH3_exact hBridge32
theorem q11EdgeS005G015082P04LogH1_exact : hsum (q11EdgeS005G015082P04LogY ^ 2) 1 5 = q11EdgeS005G015082P04LogH1 := by
  have hBridge1 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge8 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P04LogH1 = N3.frac (41701668296159229849035572378471626234594315033968155539641996435632319365889307025272813621970283) (124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625) := by simp only [q11EdgeS005G015082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P04LogH2 = N3.frac (5984650361236522557373581353870354798300078737500790110406770946508785696) (29821838916556204345024961639029593356828383251590067646266954062060796875) := by simp only [q11EdgeS005G015082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29821838916556204345024961639029593356828383251590067646266954062060796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41582921493201528474917977382473858013914570794089427079412950646787364256648169166453382441796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6613964937525407560641 : Int) * (5984650361236522557373581353870354798300078737500790110406770946508785696 : Int) * (41582921493201528474917977382473858013914570794089427079412950646787364256648169166453382441796875 : Int) = (39582267652567124705864998665922740226581413292909486743015262948318369747045952939810393391136 : Int) * 1394378180686769063769025 * 29821838916556204345024961639029593356828383251590067646266954062060796875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH2) = N3.frac (39582267652567124705864998665922740226581413292909486743015262948318369747045952939810393391136) (41582921493201528474917977382473858013914570794089427079412950646787364256648169166453382441796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41582921493201528474917977382473858013914570794089427079412950646787364256648169166453382441796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41582921493201528474917977382473858013914570794089427079412950646787364256648169166453382441796875 + (39582267652567124705864998665922740226581413292909486743015262948318369747045952939810393391136 : Int) * 3) * (124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625 : Int) = (41701668296159229849035572378471626234594315033968155539641996435632319365889307025272813621970283 : Int) * 3 * 41582921493201528474917977382473858013914570794089427079412950646787364256648169166453382441796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH2)) = N3.frac (41701668296159229849035572378471626234594315033968155539641996435632319365889307025272813621970283) (124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41701668296159229849035572378471626234594315033968155539641996435632319365889307025272813621970283 : Int) * 124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625 = (41701668296159229849035572378471626234594315033968155539641996435632319365889307025272813621970283 : Int) * 124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH2)) = q11EdgeS005G015082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 1 4 q11EdgeS005G015082P04LogH2 q11EdgeS005G015082P04LogH1 q11EdgeS005G015082P04LogH2_exact hBridge32
theorem q11EdgeS005G015082P04LogH0_exact : hsum (q11EdgeS005G015082P04LogY ^ 2) 0 6 = q11EdgeS005G015082P04LogH0 := by
  have hBridge1 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge8 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P04LogH0 = N3.frac (58074256209980131060676049142945351147372770249984328774949826156295237688030961085967923629583828584073011383486040940676) (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875) := by simp only [q11EdgeS005G015082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P04LogH1 = N3.frac (41701668296159229849035572378471626234594315033968155539641996435632319365889307025272813621970283) (124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625) := by simp only [q11EdgeS005G015082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6613964937525407560641 : Int) * (41701668296159229849035572378471626234594315033968155539641996435632319365889307025272813621970283 : Int) * (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 : Int) = (91937790649037349934863408893745348111594703872649281260665986538169503343887581392931708967607305920207071105074143801 : Int) * 1394378180686769063769025 * 124748764479604585424753932147421574041743712382268281238238851940362092769944507499360147325390625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH1) = N3.frac (91937790649037349934863408893745348111594703872649281260665986538169503343887581392931708967607305920207071105074143801) (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 + (91937790649037349934863408893745348111594703872649281260665986538169503343887581392931708967607305920207071105074143801 : Int) * 1) * (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 : Int) = (58074256209980131060676049142945351147372770249984328774949826156295237688030961085967923629583828584073011383486040940676 : Int) * 1 * 57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH1)) = N3.frac (58074256209980131060676049142945351147372770249984328774949826156295237688030961085967923629583828584073011383486040940676) (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (58074256209980131060676049142945351147372770249984328774949826156295237688030961085967923629583828584073011383486040940676 : Int) * 57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 = (58074256209980131060676049142945351147372770249984328774949826156295237688030961085967923629583828584073011383486040940676 : Int) * 57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P04LogY ^ 2) * q11EdgeS005G015082P04LogH1)) = q11EdgeS005G015082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 0 5 q11EdgeS005G015082P04LogH1 q11EdgeS005G015082P04LogH0 q11EdgeS005G015082P04LogH1_exact hBridge32
theorem q11EdgeS005G015082P04LogP0_exact : (q11EdgeS005G015082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P04LogP0 := by
  have hBridge1 : q11EdgeS005G015082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082P04LogP1_exact : (q11EdgeS005G015082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P04LogP1 := by
  have hBridge1 : q11EdgeS005G015082P04LogP1 = N3.frac (6613964937525407560641) (1394378180686769063769025) := by simp only [q11EdgeS005G015082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge10 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6613964937525407560641 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1 * 1394378180686769063769025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P04LogP0 * (q11EdgeS005G015082P04LogY ^ 2)) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6613964937525407560641 : Int) * 1394378180686769063769025 = (6613964937525407560641 : Int) * 1394378180686769063769025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P04LogP0 * (q11EdgeS005G015082P04LogY ^ 2)) = q11EdgeS005G015082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 0 q11EdgeS005G015082P04LogP0 q11EdgeS005G015082P04LogP1 q11EdgeS005G015082P04LogP0_exact hBridge19
theorem q11EdgeS005G015082P04LogP2_exact : (q11EdgeS005G015082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P04LogP2 := by
  have hBridge1 : q11EdgeS005G015082P04LogP2 = N3.frac (43744532194815468336704603594012726092330881) (1944290510775343994908765786699183126938549450625) := by simp only [q11EdgeS005G015082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P04LogP1 = N3.frac (6613964937525407560641) (1394378180686769063769025) := by simp only [q11EdgeS005G015082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge10 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge9.trans hBridge8
  have hInt11 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1944290510775343994908765786699183126938549450625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6613964937525407560641 : Int) * (6613964937525407560641 : Int) * (1944290510775343994908765786699183126938549450625 : Int) = (43744532194815468336704603594012726092330881 : Int) * 1394378180686769063769025 * 1394378180686769063769025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P04LogP1 * (q11EdgeS005G015082P04LogY ^ 2)) = N3.frac (43744532194815468336704603594012726092330881) (1944290510775343994908765786699183126938549450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1944290510775343994908765786699183126938549450625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1944290510775343994908765786699183126938549450625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43744532194815468336704603594012726092330881 : Int) * 1944290510775343994908765786699183126938549450625 = (43744532194815468336704603594012726092330881 : Int) * 1944290510775343994908765786699183126938549450625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P04LogP1 * (q11EdgeS005G015082P04LogY ^ 2)) = q11EdgeS005G015082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 1 q11EdgeS005G015082P04LogP1 q11EdgeS005G015082P04LogP2 q11EdgeS005G015082P04LogP1_exact hBridge19
theorem q11EdgeS005G015082P04LogP3_exact : (q11EdgeS005G015082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P04LogP3 := by
  have hBridge1 : q11EdgeS005G015082P04LogP3 = N3.frac (289324802144960868716057643303206292925386579465201557324044454721) (2711076265141473122274996512639053941529853022871824331478814005641890625) := by simp only [q11EdgeS005G015082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P04LogP2 = N3.frac (43744532194815468336704603594012726092330881) (1944290510775343994908765786699183126938549450625) := by simp only [q11EdgeS005G015082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge10 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge9.trans hBridge8
  have hInt11 : (1944290510775343994908765786699183126938549450625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2711076265141473122274996512639053941529853022871824331478814005641890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43744532194815468336704603594012726092330881 : Int) * (6613964937525407560641 : Int) * (2711076265141473122274996512639053941529853022871824331478814005641890625 : Int) = (289324802144960868716057643303206292925386579465201557324044454721 : Int) * 1944290510775343994908765786699183126938549450625 * 1394378180686769063769025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P04LogP2 * (q11EdgeS005G015082P04LogY ^ 2)) = N3.frac (289324802144960868716057643303206292925386579465201557324044454721) (2711076265141473122274996512639053941529853022871824331478814005641890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2711076265141473122274996512639053941529853022871824331478814005641890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2711076265141473122274996512639053941529853022871824331478814005641890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (289324802144960868716057643303206292925386579465201557324044454721 : Int) * 2711076265141473122274996512639053941529853022871824331478814005641890625 = (289324802144960868716057643303206292925386579465201557324044454721 : Int) * 2711076265141473122274996512639053941529853022871824331478814005641890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P04LogP2 * (q11EdgeS005G015082P04LogY ^ 2)) = q11EdgeS005G015082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 2 q11EdgeS005G015082P04LogP2 q11EdgeS005G015082P04LogP3 q11EdgeS005G015082P04LogP2_exact hBridge19
theorem q11EdgeS005G015082P04LogP4_exact : (q11EdgeS005G015082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P04LogP4 := by
  have hBridge1 : q11EdgeS005G015082P04LogP4 = N3.frac (1913584096943247015452989316180763377120538901653135170317756023132998642108203586236161) (3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625) := by simp only [q11EdgeS005G015082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P04LogP3 = N3.frac (289324802144960868716057643303206292925386579465201557324044454721) (2711076265141473122274996512639053941529853022871824331478814005641890625) := by simp only [q11EdgeS005G015082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge10 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge9.trans hBridge8
  have hInt11 : (2711076265141473122274996512639053941529853022871824331478814005641890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (289324802144960868716057643303206292925386579465201557324044454721 : Int) * (6613964937525407560641 : Int) * (3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625 : Int) = (1913584096943247015452989316180763377120538901653135170317756023132998642108203586236161 : Int) * 2711076265141473122274996512639053941529853022871824331478814005641890625 * 1394378180686769063769025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P04LogP3 * (q11EdgeS005G015082P04LogY ^ 2)) = N3.frac (1913584096943247015452989316180763377120538901653135170317756023132998642108203586236161) (3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1913584096943247015452989316180763377120538901653135170317756023132998642108203586236161 : Int) * 3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625 = (1913584096943247015452989316180763377120538901653135170317756023132998642108203586236161 : Int) * 3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P04LogP3 * (q11EdgeS005G015082P04LogY ^ 2)) = q11EdgeS005G015082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 3 q11EdgeS005G015082P04LogP3 q11EdgeS005G015082P04LogP4 q11EdgeS005G015082P04LogP3_exact hBridge19
theorem q11EdgeS005G015082P04LogP5_exact : (q11EdgeS005G015082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P04LogP5 := by
  have hBridge1 : q11EdgeS005G015082P04LogP5 = N3.frac (12656378122188856191592330788062234478394921874660458847540080637668710167535564262285261287305806433554539201) (5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625) := by simp only [q11EdgeS005G015082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P04LogP4 = N3.frac (1913584096943247015452989316180763377120538901653135170317756023132998642108203586236161) (3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625) := by simp only [q11EdgeS005G015082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge10 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge9.trans hBridge8
  have hInt11 : (3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1913584096943247015452989316180763377120538901653135170317756023132998642108203586236161 : Int) * (6613964937525407560641 : Int) * (5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625 : Int) = (12656378122188856191592330788062234478394921874660458847540080637668710167535564262285261287305806433554539201 : Int) * 3780265590291048043174361580224896183083142799462675189037540967889760386968015378768489312890625 * 1394378180686769063769025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P04LogP4 * (q11EdgeS005G015082P04LogY ^ 2)) = N3.frac (12656378122188856191592330788062234478394921874660458847540080637668710167535564262285261287305806433554539201) (5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12656378122188856191592330788062234478394921874660458847540080637668710167535564262285261287305806433554539201 : Int) * 5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625 = (12656378122188856191592330788062234478394921874660458847540080637668710167535564262285261287305806433554539201 : Int) * 5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P04LogP4 * (q11EdgeS005G015082P04LogY ^ 2)) = q11EdgeS005G015082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 4 q11EdgeS005G015082P04LogP4 q11EdgeS005G015082P04LogP5 q11EdgeS005G015082P04LogP4_exact hBridge19
theorem q11EdgeS005G015082P04LogP6_exact : (q11EdgeS005G015082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P04LogP6 := by
  have hBridge1 : q11EdgeS005G015082P04LogP6 = N3.frac (83708841136220753299056397197487672866855837098447824517168644472917250361409570517482684895784882797089397769855209829430219187841) (7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625) := by simp only [q11EdgeS005G015082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P04LogP5 = N3.frac (12656378122188856191592330788062234478394921874660458847540080637668710167535564262285261287305806433554539201) (5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625) := by simp only [q11EdgeS005G015082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge10 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge9.trans hBridge8
  have hInt11 : (5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12656378122188856191592330788062234478394921874660458847540080637668710167535564262285261287305806433554539201 : Int) * (6613964937525407560641 : Int) * (7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625 : Int) = (83708841136220753299056397197487672866855837098447824517168644472917250361409570517482684895784882797089397769855209829430219187841 : Int) * 5271119856302826700976471430368327799932834140555607226699014560887006198607915773143181083692383752559345846580087890625 * 1394378180686769063769025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P04LogP5 * (q11EdgeS005G015082P04LogY ^ 2)) = N3.frac (83708841136220753299056397197487672866855837098447824517168644472917250361409570517482684895784882797089397769855209829430219187841) (7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (83708841136220753299056397197487672866855837098447824517168644472917250361409570517482684895784882797089397769855209829430219187841 : Int) * 7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625 = (83708841136220753299056397197487672866855837098447824517168644472917250361409570517482684895784882797089397769855209829430219187841 : Int) * 7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P04LogP5 * (q11EdgeS005G015082P04LogY ^ 2)) = q11EdgeS005G015082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04LogY ^ 2) 5 q11EdgeS005G015082P04LogP5 q11EdgeS005G015082P04LogP6 q11EdgeS005G015082P04LogP5_exact hBridge19
def q11EdgeS005G015082P04LogPositive : QI := ⟨((151690560777 : Rat) / 1099511627776), ((151690560779 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082P04LogPositive_exact : logPos q11EdgeS005G015082P04LogArgument q11EdgeS005G015082P04LogK = q11EdgeS005G015082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082P04LogArgument q11EdgeS005G015082P04LogK q11EdgeS005G015082P04LogDown q11EdgeS005G015082P04LogUp q11EdgeS005G015082P04LogY q11EdgeS005G015082P04LogH0 q11EdgeS005G015082P04LogP6 q11EdgeS005G015082P04LogPositive
    q11EdgeS005G015082P04LogDown_exact q11EdgeS005G015082P04LogUp_exact q11EdgeS005G015082P04LogY_exact q11EdgeS005G015082P04LogH0_exact q11EdgeS005G015082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P04LogDown = N3.frac (631082100767) (549755813888) := by simp only [q11EdgeS005G015082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P04LogUp = N3.frac (1262164201535) (1099511627776) := by simp only [q11EdgeS005G015082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P04LogY = N3.frac (81326286879) (1180837914655) := by simp only [q11EdgeS005G015082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082P04LogH0 = N3.frac (58074256209980131060676049142945351147372770249984328774949826156295237688030961085967923629583828584073011383486040940676) (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875) := by simp only [q11EdgeS005G015082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P04LogP6 = N3.frac (83708841136220753299056397197487672866855837098447824517168644472917250361409570517482684895784882797089397769855209829430219187841) (7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625) := by simp only [q11EdgeS005G015082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (631082100767 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1180837914655 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1180837914655 ≤ (81326286879 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G015082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (81326286879 : Int) * (58074256209980131060676049142945351147372770249984328774949826156295237688030961085967923629583828584073011383486040940676 : Int) * (68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125 : Int) = (4722963620817391401530558928283475706430629720503182067205824190818044392038298645911512738491497374807482094054818448633355396190204 : Int) * 1180837914655 * 57982318419331093710741185734051605799261175546111679493689160169757068184687073504574991920616221278152804312380966796875 := by decide +kernel
  have hBridge21 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogH0) = N3.frac (4722963620817391401530558928283475706430629720503182067205824190818044392038298645911512738491497374807482094054818448633355396190204) (68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (4722963620817391401530558928283475706430629720503182067205824190818044392038298645911512738491497374807482094054818448633355396190204 : Int) * (68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125 : Int) = (9445927241634782803061117856566951412861259441006364134411648381636088784076597291823025476982994749614964188109636897266710792380408 : Int) * 1 * 68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogH0)) = N3.frac (9445927241634782803061117856566951412861259441006364134411648381636088784076597291823025476982994749614964188109636897266710792380408) (68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8679081346031613349993780350390243228465654395819295616516676169353309119255545286615753300594530191601642186924226948928733391917092624284967471058349609375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (81326286879 : Int) * (83708841136220753299056397197487672866855837098447824517168644472917250361409570517482684895784882797089397769855209829430219187841 : Int) * (8679081346031613349993780350390243228465654395819295616516676169353309119255545286615753300594530191601642186924226948928733391917092624284967471058349609375 : Int) = (6807729228552925300672546238483054101636022178604058742296706841228026048919861162720977316749761596227484309240587612880982662782207554638239 : Int) * 1180837914655 * 7349934515413439072890386341073259420312506560925519045546551780620009549379559497927961880678329201883448806413043391430426217268429824462890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) = N3.frac (6807729228552925300672546238483054101636022178604058742296706841228026048919861162720977316749761596227484309240587612880982662782207554638239) (8679081346031613349993780350390243228465654395819295616516676169353309119255545286615753300594530191601642186924226948928733391917092624284967471058349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1180837914655 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (81326286879 : Int) * (81326286879 : Int) * (1394378180686769063769025 : Int) = (6613964937525407560641 : Int) * 1180837914655 * 1180837914655 := by decide +kernel
  have hBridge36 : (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) = N3.frac (6613964937525407560641) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G015082P04LogY ^ 2) = (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogY) := pow_two q11EdgeS005G015082P04LogY
  have hBridge38 : (q11EdgeS005G015082P04LogY ^ 2) = N3.frac (6613964937525407560641) (1394378180686769063769025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1394378180686769063769025 - (6613964937525407560641 : Int) * 1) * (1394378180686769063769025 : Int) = (1387764215749243656208384 : Int) * 1 * 1394378180686769063769025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2)) = N3.frac (1387764215749243656208384) (1394378180686769063769025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8679081346031613349993780350390243228465654395819295616516676169353309119255545286615753300594530191601642186924226948928733391917092624284967471058349609375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1394378180686769063769025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8637913791556319346967739558850193171454898181827677555319040069058826692996846972479265379304671512641732939206878544297742791450942245044014284800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1387764215749243656208384 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (6807729228552925300672546238483054101636022178604058742296706841228026048919861162720977316749761596227484309240587612880982662782207554638239 : Int) * 1394378180686769063769025 * (8637913791556319346967739558850193171454898181827677555319040069058826692996846972479265379304671512641732939206878544297742791450942245044014284800000000000 : Int) = (6807729228552925300672546238483054101636022178604058742296706841228026048919861162720977316749761596227484309240587612880982662782207554638239 : Int) * 8679081346031613349993780350390243228465654395819295616516676169353309119255545286615753300594530191601642186924226948928733391917092624284967471058349609375 * (1387764215749243656208384 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) / ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2))) = N3.frac (6807729228552925300672546238483054101636022178604058742296706841228026048919861162720977316749761596227484309240587612880982662782207554638239) (8637913791556319346967739558850193171454898181827677555319040069058826692996846972479265379304671512641732939206878544297742791450942245044014284800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (8637913791556319346967739558850193171454898181827677555319040069058826692996846972479265379304671512641732939206878544297742791450942245044014284800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4318956895778159673483869779425096585727449090913838777659520034529413346498423486239632689652335756320866469603439272148871395725471122522007142400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (6807729228552925300672546238483054101636022178604058742296706841228026048919861162720977316749761596227484309240587612880982662782207554638239 : Int) * (4318956895778159673483869779425096585727449090913838777659520034529413346498423486239632689652335756320866469603439272148871395725471122522007142400000000000 : Int) = (6807729228552925300672546238483054101636022178604058742296706841228026048919861162720977316749761596227484309240587612880982662782207554638239 : Int) * 1 * 8637913791556319346967739558850193171454898181827677555319040069058826692996846972479265379304671512641732939206878544297742791450942245044014284800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) / ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2)))) = N3.frac (6807729228552925300672546238483054101636022178604058742296706841228026048919861162720977316749761596227484309240587612880982662782207554638239) (4318956895778159673483869779425096585727449090913838777659520034529413346498423486239632689652335756320866469603439272148871395725471122522007142400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G015082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G015082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G015082P04LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G015082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1262164201535 : Int) * 549755813888 - (631082100767 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G015082P04LogUp - q11EdgeS005G015082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1262164201534 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (631082100767 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1262164201534 : Int) = (1 : Int) * 1099511627776 * (631082100767 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G015082P04LogUp - q11EdgeS005G015082P04LogDown) / q11EdgeS005G015082P04LogDown) = N3.frac (1) (1262164201534) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4318956895778159673483869779425096585727449090913838777659520034529413346498423486239632689652335756320866469603439272148871395725471122522007142400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((9445927241634782803061117856566951412861259441006364134411648381636088784076597291823025476982994749614964188109636897266710792380408 : Int) * 4318956895778159673483869779425096585727449090913838777659520034529413346498423486239632689652335756320866469603439272148871395725471122522007142400000000000 - (6807729228552925300672546238483054101636022178604058742296706841228026048919861162720977316749761596227484309240587612880982662782207554638239 : Int) * 68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125) * (47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000 : Int) = (6554359905255780483071701920668382820164747126819341394034905842296712832891299941232914848595463289481348005517955158263835015303993442129459442942422449707 : Int) * 68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125 * 4318956895778159673483869779425096585727449090913838777659520034529413346498423486239632689652335756320866469603439272148871395725471122522007142400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) / ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2))))) = N3.frac (6554359905255780483071701920668382820164747126819341394034905842296712832891299941232914848595463289481348005517955158263835015303993442129459442942422449707) (47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G015082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((6554359905255780483071701920668382820164747126819341394034905842296712832891299941232914848595463289481348005517955158263835015303993442129459442942422449707 : Int) * 1 + (0 : Int) * 47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000) * (47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000 : Int) = (6554359905255780483071701920668382820164747126819341394034905842296712832891299941232914848595463289481348005517955158263835015303993442129459442942422449707 : Int) * 47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) / ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2))))) + ((q11EdgeS005G015082P04LogK : Rat) * L2.lo)) = N3.frac (6554359905255780483071701920668382820164747126819341394034905842296712832891299941232914848595463289481348005517955158263835015303993442129459442942422449707) (47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4318956895778159673483869779425096585727449090913838777659520034529413346498423486239632689652335756320866469603439272148871395725471122522007142400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((9445927241634782803061117856566951412861259441006364134411648381636088784076597291823025476982994749614964188109636897266710792380408 : Int) * 4318956895778159673483869779425096585727449090913838777659520034529413346498423486239632689652335756320866469603439272148871395725471122522007142400000000000 + (6807729228552925300672546238483054101636022178604058742296706841228026048919861162720977316749761596227484309240587612880982662782207554638239 : Int) * 68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125) * (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 : Int) = (1310871981051186050622946017004999523236398750801915477304567026317808672088361391561198217108208630196463300054614432583727661646295364749608130301724898193 : Int) * 68467719969145124537392007536619533616153671071574396407067634127634222193152530280877036061603932036659996154672232030334669970703125 * 4318956895778159673483869779425096585727449090913838777659520034529413346498423486239632689652335756320866469603439272148871395725471122522007142400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) / ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2))))) = N3.frac (1310871981051186050622946017004999523236398750801915477304567026317808672088361391561198217108208630196463300054614432583727661646295364749608130301724898193) (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1262164201534 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1310871981051186050622946017004999523236398750801915477304567026317808672088361391561198217108208630196463300054614432583727661646295364749608130301724898193 : Int) * 1262164201534 + (1 : Int) * 9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000) * (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 : Int) = (1310871981058714156046284626642527735754838851135384984749373510997470634119421422899949897433226654236962539207317443311556218297037408588561684221724898193 : Int) * 9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 * 1262164201534 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) / ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2))))) + ((q11EdgeS005G015082P04LogUp - q11EdgeS005G015082P04LogDown) / q11EdgeS005G015082P04LogDown)) = N3.frac (1310871981058714156046284626642527735754838851135384984749373510997470634119421422899949897433226654236962539207317443311556218297037408588561684221724898193) (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G015082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1310871981058714156046284626642527735754838851135384984749373510997470634119421422899949897433226654236962539207317443311556218297037408588561684221724898193 : Int) * 1 + (0 : Int) * 9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000) * (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 : Int) = (1310871981058714156046284626642527735754838851135384984749373510997470634119421422899949897433226654236962539207317443311556218297037408588561684221724898193 : Int) * 9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) / ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2))))) + ((q11EdgeS005G015082P04LogUp - q11EdgeS005G015082P04LogDown) / q11EdgeS005G015082P04LogDown)) + ((q11EdgeS005G015082P04LogK : Rat) * L2.hi)) = N3.frac (1310871981058714156046284626642527735754838851135384984749373510997470634119421422899949897433226654236962539207317443311556218297037408588561684221724898193) (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000 : Nat) := by decide +kernel
  have hInt113 : (151690560777 : Int) * 47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000 ≤ (6554359905255780483071701920668382820164747126819341394034905842296712832891299941232914848595463289481348005517955158263835015303993442129459442942422449707 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (6554359905255780483071701920668382820164747126819341394034905842296712832891299941232914848595463289481348005517955158263835015303993442129459442942422449707 : Int) * 1099511627776 < ((151690560777 : Int)+1) * 47508525853559756408322567573676062443001940000052226554254720379823546811482658348635959586175693319529531165637831993637585352980182347742078566400000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) / ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2))))) + ((q11EdgeS005G015082P04LogK : Rat) * L2.lo))) = N3.frac (151690560777) 1099511627776 := root129_rdn_cert (151690560777 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 : Nat) := by decide +kernel
  have hInt117 : ((151690560779 : Int)-1) * 9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 < (1310871981058714156046284626642527735754838851135384984749373510997470634119421422899949897433226654236962539207317443311556218297037408588561684221724898193 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1310871981058714156046284626642527735754838851135384984749373510997470634119421422899949897433226654236962539207317443311556218297037408588561684221724898193 : Int) * 1099511627776 ≤ (151690560779 : Int) * 9501705170711951281664513514735212488600388000010445310850944075964709362296531669727191917235138663905906233127566398727517070596036469548415713280000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) / ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2))))) + ((q11EdgeS005G015082P04LogUp - q11EdgeS005G015082P04LogDown) / q11EdgeS005G015082P04LogDown)) + ((q11EdgeS005G015082P04LogK : Rat) * L2.hi))) = N3.frac (151690560779) 1099511627776 := root129_rup_cert (151690560779 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G015082P04LogPositive.lo = N3.frac (151690560777) (1099511627776) := by simp only [q11EdgeS005G015082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G015082P04LogPositive.hi = N3.frac (151690560779) (1099511627776) := by simp only [q11EdgeS005G015082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (151690560777 : Int) * 1099511627776 = (151690560777 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) / ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2))))) + ((q11EdgeS005G015082P04LogK : Rat) * L2.lo))) = q11EdgeS005G015082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (151690560779 : Int) * 1099511627776 = (151690560779 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P04LogY * q11EdgeS005G015082P04LogP6) / ((1 : Rat) - (q11EdgeS005G015082P04LogY ^ 2))))) + ((q11EdgeS005G015082P04LogUp - q11EdgeS005G015082P04LogDown) / q11EdgeS005G015082P04LogDown)) + ((q11EdgeS005G015082P04LogK : Rat) * L2.hi))) = q11EdgeS005G015082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G015082P04LogValue : QI := ⟨((151690560777 : Rat) / 1099511627776), ((151690560779 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082P04LogValue_exact : logI q11EdgeS005G015082P04LogArgument = q11EdgeS005G015082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082P04LogArgument q11EdgeS005G015082P04LogK q11EdgeS005G015082P04LogPositive q11EdgeS005G015082P04LogValue q11EdgeS005G015082P04LogK_exact q11EdgeS005G015082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P04LogArgument = N3.frac (175103029247118173897602241222920841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (175103029247118173897602241222920841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P04LogPositive.lo = N3.frac (151690560777) (1099511627776) := by simp only [q11EdgeS005G015082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082P04LogPositive.hi = N3.frac (151690560779) (1099511627776) := by simp only [q11EdgeS005G015082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082P04LogValue.lo = N3.frac (151690560777) (1099511627776) := by simp only [q11EdgeS005G015082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082P04LogValue.hi = N3.frac (151690560779) (1099511627776) := by simp only [q11EdgeS005G015082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (151690560777 : Int) * 1099511627776 = (151690560777 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082P04LogPositive.lo = q11EdgeS005G015082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (151690560779 : Int) * 1099511627776 = (151690560779 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082P04LogPositive.hi = q11EdgeS005G015082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082P04AtanMagnitude : Rat := ((32007963461916221 : Rat) / 417227179750000000)
def q11EdgeS005G015082P04AtanReduced : Rat := ((32007963461916221 : Rat) / 417227179750000000)
def q11EdgeS005G015082P04AtanRatio : Rat := ((32007963461916221 : Rat) / 417227179750000000)
def q11EdgeS005G015082P04AtanDown : Rat := ((21087509225 : Rat) / 274877906944)
def q11EdgeS005G015082P04AtanUp : Rat := ((84350036901 : Rat) / 1099511627776)
def q11EdgeS005G015082P04AtanIndex : Nat := 0
theorem q11EdgeS005G015082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082P04AtanArgument = q11EdgeS005G015082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082P04AtanArgument = N3.frac (-32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-32007963461916221 : Int) * 1 < (0 : Int) * 417227179750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G015082P04AtanArgument) = N3.frac (32007963461916221) (417227179750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-32007963461916221) (417227179750000000))
  have hBridge8 : q11EdgeS005G015082P04AtanMagnitude = N3.frac (32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (32007963461916221 : Int) * 417227179750000000 = (32007963461916221 : Int) * 417227179750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G015082P04AtanArgument) = q11EdgeS005G015082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G015082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082P04AtanMagnitude = q11EdgeS005G015082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G015082P04AtanMagnitude = N3.frac (32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (32007963461916221 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P04AtanReduced = N3.frac (32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32007963461916221 : Int) * 417227179750000000 = (32007963461916221 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P04AtanMagnitude = q11EdgeS005G015082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P04AtanIndex_exact : atIdx q11EdgeS005G015082P04AtanReduced = q11EdgeS005G015082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G015082P04AtanReduced = N3.frac (32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (32007963461916221 : Int) * 8 < (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G015082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G015082P04AtanIndex]
theorem q11EdgeS005G015082P04AtanRatio_exact : (q11EdgeS005G015082P04AtanReduced - (q11EdgeS005G015082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082P04AtanReduced * ((q11EdgeS005G015082P04AtanIndex : Rat) / 4)) = q11EdgeS005G015082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G015082P04AtanReduced = N3.frac (32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G015082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G015082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G015082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((32007963461916221 : Int) * 1 - (0 : Int) * 417227179750000000) * (417227179750000000 : Int) = (32007963461916221 : Int) * 417227179750000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082P04AtanReduced - ((q11EdgeS005G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (32007963461916221) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32007963461916221 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 417227179750000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P04AtanReduced * ((q11EdgeS005G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082P04AtanReduced * ((q11EdgeS005G015082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (32007963461916221 : Int) * 1 * (417227179750000000 : Int) = (32007963461916221 : Int) * 417227179750000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082P04AtanReduced - ((q11EdgeS005G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P04AtanReduced * ((q11EdgeS005G015082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32007963461916221) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082P04AtanRatio = N3.frac (32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (32007963461916221 : Int) * 417227179750000000 = (32007963461916221 : Int) * 417227179750000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082P04AtanReduced - ((q11EdgeS005G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P04AtanReduced * ((q11EdgeS005G015082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082P04AtanDown_exact : rdn q11EdgeS005G015082P04AtanRatio = q11EdgeS005G015082P04AtanDown := by
  have hBridge1 : q11EdgeS005G015082P04AtanRatio = N3.frac (32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (417227179750000000 : Nat) := by decide +kernel
  have hInt3 : (84350036900 : Int) * 417227179750000000 ≤ (32007963461916221 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (32007963461916221 : Int) * 1099511627776 < ((84350036900 : Int)+1) * 417227179750000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082P04AtanRatio) = N3.frac (84350036900) 1099511627776 := root129_rdn_cert (84350036900 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84350036900 : Int) * 274877906944 = (21087509225 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082P04AtanRatio) = q11EdgeS005G015082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082P04AtanUp_exact : rup q11EdgeS005G015082P04AtanRatio = q11EdgeS005G015082P04AtanUp := by
  have hBridge1 : q11EdgeS005G015082P04AtanRatio = N3.frac (32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (417227179750000000 : Nat) := by decide +kernel
  have hInt3 : ((84350036901 : Int)-1) * 417227179750000000 < (32007963461916221 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (32007963461916221 : Int) * 1099511627776 ≤ (84350036901 : Int) * 417227179750000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082P04AtanRatio) = N3.frac (84350036901) 1099511627776 := root129_rup_cert (84350036901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P04AtanUp = N3.frac (84350036901) (1099511627776) := by simp only [q11EdgeS005G015082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84350036901 : Int) * 1099511627776 = (84350036901 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082P04AtanRatio) = q11EdgeS005G015082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082P04AtanH0 : Rat := ((1703263198751603413934503657873863784823899220984283487425430352729826591011784632761858223017472635445277111741144593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS005G015082P04AtanH1 : Rat := ((7502410233278082978058249931069872853329396978441697366646300247302750482959197473588334275071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS005G015082P04AtanH2 : Rat := ((297680961002862609701073242620020640857499510408337687341958728277310133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G015082P04AtanH3 : Rat := ((562615397948929610722462577748556051223454152479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G015082P04AtanH4 : Rat := ((827134353577227416704871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G015082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P04AtanP1 : Rat := ((444683045314460100625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G015082P04AtanP2 : Rat := ((197743010790142175252747961135085125390625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G015082P04AtanP3 : Rat := ((87932964227810565545274177163126818559212397201401679931640625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G015082P04AtanP4 : Rat := ((39102298316350284749176442325573771142004017993034825244817585633050879058837890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G015082P04AtanP5 : Rat := ((17388129094109130572109120240576452863138911207552819543152396144467945777749501119088821506500244140625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G015082P04AtanP6 : Rat := ((7732206197889412569722122955287367383811474869107446164464516310110435054643793671225476780924236776943264067173004150390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G015082P04AtanH6_exact : hsum (-q11EdgeS005G015082P04AtanDown ^ 2) 6 0 = q11EdgeS005G015082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge8 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (-444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082P04AtanH5_exact : hsum (-q11EdgeS005G015082P04AtanDown ^ 2) 5 1 = q11EdgeS005G015082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge8 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (-444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-444683045314460100625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH6)) = q11EdgeS005G015082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P04AtanDown ^ 2) 5 0 q11EdgeS005G015082P04AtanH6 q11EdgeS005G015082P04AtanH5 q11EdgeS005G015082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b4642736a93b51c : q11EdgeS005G015082P04AtanH4 = N3.frac (827134353577227416704871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanH4_exact : hsum (-q11EdgeS005G015082P04AtanDown ^ 2) 4 2 = q11EdgeS005G015082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge8 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (-444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P04AtanH4 = N3.frac (827134353577227416704871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4b4642736a93b51c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-444683045314460100625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-444683045314460100625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH5) = N3.frac (-444683045314460100625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-444683045314460100625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827134353577227416704871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH5)) = N3.frac (827134353577227416704871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827134353577227416704871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827134353577227416704871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH5)) = q11EdgeS005G015082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P04AtanDown ^ 2) 4 1 q11EdgeS005G015082P04AtanH5 q11EdgeS005G015082P04AtanH4 q11EdgeS005G015082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a04b5c9de34db011 : q11EdgeS005G015082P04AtanH3 = N3.frac (562615397948929610722462577748556051223454152479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanH3_exact : hsum (-q11EdgeS005G015082P04AtanDown ^ 2) 3 3 = q11EdgeS005G015082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge8 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (-444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P04AtanH3 = N3.frac (562615397948929610722462577748556051223454152479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a04b5c9de34db011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P04AtanH4 = N3.frac (827134353577227416704871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4b4642736a93b51c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-444683045314460100625 : Int) * (827134353577227416704871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-367812623232928882374095164777717540587644375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH4) = N3.frac (-367812623232928882374095164777717540587644375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-367812623232928882374095164777717540587644375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562615397948929610722462577748556051223454152479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH4)) = N3.frac (562615397948929610722462577748556051223454152479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562615397948929610722462577748556051223454152479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562615397948929610722462577748556051223454152479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH4)) = q11EdgeS005G015082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P04AtanDown ^ 2) 3 2 q11EdgeS005G015082P04AtanH4 q11EdgeS005G015082P04AtanH3 q11EdgeS005G015082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4f30aafe2f7a010e : q11EdgeS005G015082P04AtanH2 = N3.frac (297680961002862609701073242620020640857499510408337687341958728277310133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanH2_exact : hsum (-q11EdgeS005G015082P04AtanDown ^ 2) 2 4 = q11EdgeS005G015082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge8 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (-444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P04AtanH2 = N3.frac (297680961002862609701073242620020640857499510408337687341958728277310133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4f30aafe2f7a010e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P04AtanH3 = N3.frac (562615397948929610722462577748556051223454152479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a04b5c9de34db011
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-444683045314460100625 : Int) * (562615397948929610722462577748556051223454152479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-250185528500736868438924132970604810357829389758436065703620433199375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH3) = N3.frac (-250185528500736868438924132970604810357829389758436065703620433199375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-250185528500736868438924132970604810357829389758436065703620433199375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297680961002862609701073242620020640857499510408337687341958728277310133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH3)) = N3.frac (297680961002862609701073242620020640857499510408337687341958728277310133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297680961002862609701073242620020640857499510408337687341958728277310133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297680961002862609701073242620020640857499510408337687341958728277310133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH3)) = q11EdgeS005G015082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P04AtanDown ^ 2) 2 3 q11EdgeS005G015082P04AtanH3 q11EdgeS005G015082P04AtanH2 q11EdgeS005G015082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5758219ae96e7e9a : q11EdgeS005G015082P04AtanH1 = N3.frac (7502410233278082978058249931069872853329396978441697366646300247302750482959197473588334275071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanH1_exact : hsum (-q11EdgeS005G015082P04AtanDown ^ 2) 1 5 = q11EdgeS005G015082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge8 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (-444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P04AtanH1 = N3.frac (7502410233278082978058249931069872853329396978441697366646300247302750482959197473588334275071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5758219ae96e7e9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P04AtanH2 = N3.frac (297680961002862609701073242620020640857499510408337687341958728277310133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4f30aafe2f7a010e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-444683045314460100625 : Int) * (297680961002862609701073242620020640857499510408337687341958728277310133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-26474735254177596789925333291188829916830204547603015704874853511042800966094992465502426625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH2) = N3.frac (-26474735254177596789925333291188829916830204547603015704874853511042800966094992465502426625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-26474735254177596789925333291188829916830204547603015704874853511042800966094992465502426625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7502410233278082978058249931069872853329396978441697366646300247302750482959197473588334275071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH2)) = N3.frac (7502410233278082978058249931069872853329396978441697366646300247302750482959197473588334275071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7502410233278082978058249931069872853329396978441697366646300247302750482959197473588334275071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7502410233278082978058249931069872853329396978441697366646300247302750482959197473588334275071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH2)) = q11EdgeS005G015082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P04AtanDown ^ 2) 1 4 q11EdgeS005G015082P04AtanH2 q11EdgeS005G015082P04AtanH1 q11EdgeS005G015082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_05a0ef225ffaab2c : q11EdgeS005G015082P04AtanH0 = N3.frac (1703263198751603413934503657873863784823899220984283487425430352729826591011784632761858223017472635445277111741144593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanH0_exact : hsum (-q11EdgeS005G015082P04AtanDown ^ 2) 0 6 = q11EdgeS005G015082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge8 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (-444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P04AtanH0 = N3.frac (1703263198751603413934503657873863784823899220984283487425430352729826591011784632761858223017472635445277111741144593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_05a0ef225ffaab2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P04AtanH1 = N3.frac (7502410233278082978058249931069872853329396978441697366646300247302750482959197473588334275071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5758219ae96e7e9a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-444683045314460100625 : Int) * (7502410233278082978058249931069872853329396978441697366646300247302750482959197473588334275071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-3336194629732466947332266463606488108616986167751171380080105341566233216188301845022184147230273247159963089019375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH1) = N3.frac (-3336194629732466947332266463606488108616986167751171380080105341566233216188301845022184147230273247159963089019375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-3336194629732466947332266463606488108616986167751171380080105341566233216188301845022184147230273247159963089019375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1703263198751603413934503657873863784823899220984283487425430352729826591011784632761858223017472635445277111741144593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH1)) = N3.frac (1703263198751603413934503657873863784823899220984283487425430352729826591011784632761858223017472635445277111741144593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1703263198751603413934503657873863784823899220984283487425430352729826591011784632761858223017472635445277111741144593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1703263198751603413934503657873863784823899220984283487425430352729826591011784632761858223017472635445277111741144593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P04AtanDown ^ 2)) * q11EdgeS005G015082P04AtanH1)) = q11EdgeS005G015082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P04AtanDown ^ 2) 0 5 q11EdgeS005G015082P04AtanH1 q11EdgeS005G015082P04AtanH0 q11EdgeS005G015082P04AtanH1_exact hBridge33
theorem q11EdgeS005G015082P04AtanP0_exact : (q11EdgeS005G015082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G015082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8439ed2fd6876c7f : q11EdgeS005G015082P04AtanP1 = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanP1_exact : (q11EdgeS005G015082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G015082P04AtanP1 = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8439ed2fd6876c7f
  have hBridge2 : q11EdgeS005G015082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge10 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (444683045314460100625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P04AtanP0 * (q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (444683045314460100625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (444683045314460100625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P04AtanP0 * (q11EdgeS005G015082P04AtanDown ^ 2)) = q11EdgeS005G015082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04AtanDown ^ 2) 0 q11EdgeS005G015082P04AtanP0 q11EdgeS005G015082P04AtanP1 q11EdgeS005G015082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_27cead2a2997f6db : q11EdgeS005G015082P04AtanP2 = N3.frac (197743010790142175252747961135085125390625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanP2_exact : (q11EdgeS005G015082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G015082P04AtanP2 = N3.frac (197743010790142175252747961135085125390625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_27cead2a2997f6db
  have hBridge2 : q11EdgeS005G015082P04AtanP1 = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8439ed2fd6876c7f
  have hBridge3 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge10 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (444683045314460100625 : Int) * (444683045314460100625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (197743010790142175252747961135085125390625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P04AtanP1 * (q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (197743010790142175252747961135085125390625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (197743010790142175252747961135085125390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (197743010790142175252747961135085125390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P04AtanP1 * (q11EdgeS005G015082P04AtanDown ^ 2)) = q11EdgeS005G015082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04AtanDown ^ 2) 1 q11EdgeS005G015082P04AtanP1 q11EdgeS005G015082P04AtanP2 q11EdgeS005G015082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9eb848c8494fbf19 : q11EdgeS005G015082P04AtanP3 = N3.frac (87932964227810565545274177163126818559212397201401679931640625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanP3_exact : (q11EdgeS005G015082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G015082P04AtanP3 = N3.frac (87932964227810565545274177163126818559212397201401679931640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9eb848c8494fbf19
  have hBridge2 : q11EdgeS005G015082P04AtanP2 = N3.frac (197743010790142175252747961135085125390625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_27cead2a2997f6db
  have hBridge3 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge10 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (197743010790142175252747961135085125390625 : Int) * (444683045314460100625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (87932964227810565545274177163126818559212397201401679931640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P04AtanP2 * (q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (87932964227810565545274177163126818559212397201401679931640625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87932964227810565545274177163126818559212397201401679931640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (87932964227810565545274177163126818559212397201401679931640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P04AtanP2 * (q11EdgeS005G015082P04AtanDown ^ 2)) = q11EdgeS005G015082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04AtanDown ^ 2) 2 q11EdgeS005G015082P04AtanP2 q11EdgeS005G015082P04AtanP3 q11EdgeS005G015082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e6035bf923853109 : q11EdgeS005G015082P04AtanP4 = N3.frac (39102298316350284749176442325573771142004017993034825244817585633050879058837890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanP4_exact : (q11EdgeS005G015082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G015082P04AtanP4 = N3.frac (39102298316350284749176442325573771142004017993034825244817585633050879058837890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e6035bf923853109
  have hBridge2 : q11EdgeS005G015082P04AtanP3 = N3.frac (87932964227810565545274177163126818559212397201401679931640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9eb848c8494fbf19
  have hBridge3 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge10 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87932964227810565545274177163126818559212397201401679931640625 : Int) * (444683045314460100625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (39102298316350284749176442325573771142004017993034825244817585633050879058837890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P04AtanP3 * (q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (39102298316350284749176442325573771142004017993034825244817585633050879058837890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39102298316350284749176442325573771142004017993034825244817585633050879058837890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (39102298316350284749176442325573771142004017993034825244817585633050879058837890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P04AtanP3 * (q11EdgeS005G015082P04AtanDown ^ 2)) = q11EdgeS005G015082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04AtanDown ^ 2) 3 q11EdgeS005G015082P04AtanP3 q11EdgeS005G015082P04AtanP4 q11EdgeS005G015082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_194e7a3e4e3ad923 : q11EdgeS005G015082P04AtanP5 = N3.frac (17388129094109130572109120240576452863138911207552819543152396144467945777749501119088821506500244140625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanP5_exact : (q11EdgeS005G015082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G015082P04AtanP5 = N3.frac (17388129094109130572109120240576452863138911207552819543152396144467945777749501119088821506500244140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_194e7a3e4e3ad923
  have hBridge2 : q11EdgeS005G015082P04AtanP4 = N3.frac (39102298316350284749176442325573771142004017993034825244817585633050879058837890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e6035bf923853109
  have hBridge3 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge10 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39102298316350284749176442325573771142004017993034825244817585633050879058837890625 : Int) * (444683045314460100625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (17388129094109130572109120240576452863138911207552819543152396144467945777749501119088821506500244140625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P04AtanP4 * (q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (17388129094109130572109120240576452863138911207552819543152396144467945777749501119088821506500244140625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17388129094109130572109120240576452863138911207552819543152396144467945777749501119088821506500244140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (17388129094109130572109120240576452863138911207552819543152396144467945777749501119088821506500244140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P04AtanP4 * (q11EdgeS005G015082P04AtanDown ^ 2)) = q11EdgeS005G015082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04AtanDown ^ 2) 4 q11EdgeS005G015082P04AtanP4 q11EdgeS005G015082P04AtanP5 q11EdgeS005G015082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_37665230de79bf1d : q11EdgeS005G015082P04AtanP6 = N3.frac (7732206197889412569722122955287367383811474869107446164464516310110435054643793671225476780924236776943264067173004150390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanP6_exact : (q11EdgeS005G015082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G015082P04AtanP6 = N3.frac (7732206197889412569722122955287367383811474869107446164464516310110435054643793671225476780924236776943264067173004150390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_37665230de79bf1d
  have hBridge2 : q11EdgeS005G015082P04AtanP5 = N3.frac (17388129094109130572109120240576452863138911207552819543152396144467945777749501119088821506500244140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_194e7a3e4e3ad923
  have hBridge3 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21087509225 : Int) * (21087509225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (444683045314460100625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P04AtanDown ^ 2) = (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanDown) := pow_two q11EdgeS005G015082P04AtanDown
  have hBridge10 : (q11EdgeS005G015082P04AtanDown ^ 2) = N3.frac (444683045314460100625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17388129094109130572109120240576452863138911207552819543152396144467945777749501119088821506500244140625 : Int) * (444683045314460100625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (7732206197889412569722122955287367383811474869107446164464516310110435054643793671225476780924236776943264067173004150390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P04AtanP5 * (q11EdgeS005G015082P04AtanDown ^ 2)) = N3.frac (7732206197889412569722122955287367383811474869107446164464516310110435054643793671225476780924236776943264067173004150390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7732206197889412569722122955287367383811474869107446164464516310110435054643793671225476780924236776943264067173004150390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (7732206197889412569722122955287367383811474869107446164464516310110435054643793671225476780924236776943264067173004150390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P04AtanP5 * (q11EdgeS005G015082P04AtanDown ^ 2)) = q11EdgeS005G015082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P04AtanDown ^ 2) 5 q11EdgeS005G015082P04AtanP5 q11EdgeS005G015082P04AtanP6 q11EdgeS005G015082P04AtanP5_exact hBridge19
def q11EdgeS005G015082P04AtanSeries : QI := ⟨((35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Rat) / (9009 * 2 ^ 494)), ((35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G015082P04AtanShifted : QI := ⟨((35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Rat) / (9009 * 2 ^ 494)), ((35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G015082P04AtanPositive : QI := ⟨((35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Rat) / (9009 * 2 ^ 494)), ((35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G015082P04AtanValue : QI := ⟨((-21046285705 : Rat) / 274877906944), ((-42092571409 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_88b1105ff33fef6a : q11EdgeS005G015082P04AtanSeries.lo = N3.frac (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fee44ae31dfe9ddb : q11EdgeS005G015082P04AtanSeries.hi = N3.frac (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanSeries_exact : atser q11EdgeS005G015082P04AtanRatio = q11EdgeS005G015082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082P04AtanRatio q11EdgeS005G015082P04AtanDown q11EdgeS005G015082P04AtanUp q11EdgeS005G015082P04AtanH0 q11EdgeS005G015082P04AtanP6 q11EdgeS005G015082P04AtanSeries
    q11EdgeS005G015082P04AtanDown_exact q11EdgeS005G015082P04AtanUp_exact q11EdgeS005G015082P04AtanH0_exact q11EdgeS005G015082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P04AtanDown = N3.frac (21087509225) (274877906944) := by simp only [q11EdgeS005G015082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P04AtanUp = N3.frac (84350036901) (1099511627776) := by simp only [q11EdgeS005G015082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P04AtanH0 = N3.frac (1703263198751603413934503657873863784823899220984283487425430352729826591011784632761858223017472635445277111741144593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_05a0ef225ffaab2c
  have hBridge7 : q11EdgeS005G015082P04AtanP6 = N3.frac (7732206197889412569722122955287367383811474869107446164464516310110435054643793671225476780924236776943264067173004150390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_37665230de79bf1d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (21087509225 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G015082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (21087509225 : Int) * (1703263198751603413934503657873863784823899220984283487425430352729826591011784632761858223017472635445277111741144593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (35917578416277445474885339431211346448867389822976391621098934062785222170611310527078922506023061536137343076522742416946370425 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanH0) = N3.frac (35917578416277445474885339431211346448867389822976391621098934062785222170611310527078922506023061536137343076522742416946370425) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21087509225 : Int) * (7732206197889412569722122955287367383811474869107446164464516310110435054643793671225476780924236776943264067173004150390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (163052969527595163093846223506206622232088591963158938509336354874616759983564378130963858672763147059875348318121744692325592041015625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanP6) = N3.frac (163052969527595163093846223506206622232088591963158938509336354874616759983564378130963858672763147059875348318121744692325592041015625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (163052969527595163093846223506206622232088591963158938509336354874616759983564378130963858672763147059875348318121744692325592041015625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (163052969527595163093846223506206622232088591963158938509336354874616759983564378130963858672763147059875348318121744692325592041015625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanP6) / (13 : Rat)) = N3.frac (163052969527595163093846223506206622232088591963158938509336354874616759983564378130963858672763147059875348318121744692325592041015625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((35917578416277445474885339431211346448867389822976391621098934062785222170611310527078922506023061536137343076522742416946370425 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (163052969527595163093846223506206622232088591963158938509336354874616759983564378130963858672763147059875348318121744692325592041015625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanH0) - ((q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanP6) / (13 : Rat))) = N3.frac (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((35917578416277445474885339431211346448867389822976391621098934062785222170611310527078922506023061536137343076522742416946370425 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (163052969527595163093846223506206622232088591963158938509336354874616759983564378130963858672763147059875348318121744692325592041015625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (35280121439445239786840970119347251753939559808992700660932898773777052258805743819540808972196186635888804361940160644129047396813071797159589886714525 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanH0) + ((q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanP6) / (13 : Rat))) = N3.frac (35280121439445239786840970119347251753939559808992700660932898773777052258805743819540808972196186635888804361940160644129047396813071797159589886714525) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((84350036901 : Int) * 274877906944 - (21087509225 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G015082P04AtanUp - q11EdgeS005G015082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((35280121439445239786840970119347251753939559808992700660932898773777052258805743819540808972196186635888804361940160644129047396813071797159589886714525 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanH0) + ((q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P04AtanUp - q11EdgeS005G015082P04AtanDown)) = N3.frac (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G015082P04AtanSeries.lo = N3.frac (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88b1105ff33fef6a
  have hBridge52 : q11EdgeS005G015082P04AtanSeries.hi = N3.frac (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fee44ae31dfe9ddb
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanH0) - ((q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanP6) / (13 : Rat))) = q11EdgeS005G015082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanH0) + ((q11EdgeS005G015082P04AtanDown * q11EdgeS005G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P04AtanUp - q11EdgeS005G015082P04AtanDown)) = q11EdgeS005G015082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_658f7aa95d31213d : q11EdgeS005G015082P04AtanShifted.lo = N3.frac (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4af369f9ea0c0d26 : q11EdgeS005G015082P04AtanShifted.hi = N3.frac (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanShifted_exact : atanS q11EdgeS005G015082P04AtanReduced = q11EdgeS005G015082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082P04AtanReduced q11EdgeS005G015082P04AtanRatio q11EdgeS005G015082P04AtanIndex q11EdgeS005G015082P04AtanSeries q11EdgeS005G015082P04AtanShifted
    q11EdgeS005G015082P04AtanIndex_exact q11EdgeS005G015082P04AtanRatio_exact q11EdgeS005G015082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P04AtanSeries.lo = N3.frac (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88b1105ff33fef6a
  have hBridge5 : q11EdgeS005G015082P04AtanSeries.hi = N3.frac (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fee44ae31dfe9ddb
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G015082P04AtanSeries.lo) = N3.frac (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G015082P04AtanSeries.hi) = N3.frac (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G015082P04AtanShifted.lo = N3.frac (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_658f7aa95d31213d
  have hBridge17 : q11EdgeS005G015082P04AtanShifted.hi = N3.frac (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4af369f9ea0c0d26
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G015082P04AtanSeries.lo) = q11EdgeS005G015082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G015082P04AtanSeries.hi) = q11EdgeS005G015082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G015082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c2f450dfa269c351 : q11EdgeS005G015082P04AtanPositive.lo = N3.frac (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_659f46e0d5050d67 : q11EdgeS005G015082P04AtanPositive.hi = N3.frac (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P04AtanPositive_exact : atanP q11EdgeS005G015082P04AtanMagnitude = q11EdgeS005G015082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082P04AtanMagnitude q11EdgeS005G015082P04AtanReduced q11EdgeS005G015082P04AtanShifted q11EdgeS005G015082P04AtanPositive
    q11EdgeS005G015082P04AtanReduced_exact q11EdgeS005G015082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P04AtanMagnitude = N3.frac (32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (32007963461916221 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P04AtanShifted.lo = N3.frac (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_658f7aa95d31213d
  have hBridge10 : q11EdgeS005G015082P04AtanShifted.hi = N3.frac (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4af369f9ea0c0d26
  have hBridge11 : q11EdgeS005G015082P04AtanPositive.lo = N3.frac (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c2f450dfa269c351
  have hBridge12 : q11EdgeS005G015082P04AtanPositive.hi = N3.frac (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_659f46e0d5050d67
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt15 : (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G015082P04AtanShifted.lo = q11EdgeS005G015082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G015082P04AtanShifted.hi = q11EdgeS005G015082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G015082P04AtanValue_exact : atanI q11EdgeS005G015082P04AtanArgument = q11EdgeS005G015082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082P04AtanArgument q11EdgeS005G015082P04AtanMagnitude q11EdgeS005G015082P04AtanPositive q11EdgeS005G015082P04AtanValue
    q11EdgeS005G015082P04AtanMagnitude_exact q11EdgeS005G015082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P04AtanArgument = N3.frac (-32007963461916221) (417227179750000000) := by simp only [q11EdgeS005G015082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-32007963461916221 : Int) * 1 < (0 : Int) * 417227179750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P04AtanPositive.lo = N3.frac (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c2f450dfa269c351
  have hBridge10 : q11EdgeS005G015082P04AtanPositive.hi = N3.frac (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_659f46e0d5050d67
  have hBridge11 : (-q11EdgeS005G015082P04AtanPositive.hi) = N3.frac (-35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381) (((9009 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((9009 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (-84185142820 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) ≤ (-35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 409395397045381418962452004759220943260632275149006899996699203806890027943056803327484748287541102696854608543954696664897041150500332271696282610827264 rfl
  have hInt14 : (-35280121439864317551140433957872618677796393911392185782112549871701912751888520097724079493235908567145143303516922855786701924621277443628210010612381 : Int) * 1099511627776 < ((-84185142820 : Int)+1) * ((9009 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 51385477744248926458623401158276568650613477863523892010409732680267305991469963312255568302522499674588174851438876455759806727966566259826165905620991 rfl
  have hBridge15 : (rdn (-q11EdgeS005G015082P04AtanPositive.hi)) = N3.frac (-84185142820) 1099511627776 := root129_rdn_cert (-84185142820 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G015082P04AtanPositive.lo) = N3.frac (-35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275) (((9009 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((9009 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt18 : ((-84185142818 : Int)-1) * ((9009 * 2 ^ 494 : Nat) : Int) < (-35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 409643877234792868365816350618398875486979935840365478716381322730129082335945831483694445922318465227171566649646866115309482750500332271696282610827263 rfl
  have hInt19 : (-35280121439445013795425204872451203683073780206614286986144437835488278318617887600711471751968097119980683912218335656896278480074928233889021039058275 : Int) * 1099511627776 ≤ (-84185142818 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51136997554837477055259055299098636424265817172165313290727613757028251598580935156045870667745137144271216745746707005347365127966566259826165905620992 rfl
  have hBridge20 : (rup (-q11EdgeS005G015082P04AtanPositive.lo)) = N3.frac (-84185142818) 1099511627776 := root129_rup_cert (-84185142818 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G015082P04AtanValue.lo = N3.frac (-21046285705) (274877906944) := by simp only [q11EdgeS005G015082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G015082P04AtanValue.hi = N3.frac (-42092571409) (549755813888) := by simp only [q11EdgeS005G015082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-84185142820 : Int) * 274877906944 = (-21046285705 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G015082P04AtanPositive.hi)) = q11EdgeS005G015082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-84185142818 : Int) * 549755813888 = (-42092571409 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G015082P04AtanPositive.lo)) = q11EdgeS005G015082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G015082P04 : EV := ⟨⟨((-3019829167 : Rat) / 549755813888), ((-6039658331 : Rat) / 1099511627776)⟩, ⟨((151690560777 : Rat) / 2199023255552), ((151690560779 : Rat) / 2199023255552)⟩, ⟨((-21046285705 : Rat) / 274877906944), ((-42092571409 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G015082P04AtU_exact : edge q11EdgeS005G015082P04U q11EdgeS005G015082Y = q11EdgeS005G015082P04 := by
  refine q11Edge082_exact q11EdgeS005G015082P04U q11EdgeS005G015082Y q11EdgeS005G015082P04LogArgument q11EdgeS005G015082P04AtanArgument q11EdgeS005G015082P04LogValue q11EdgeS005G015082P04AtanValue q11EdgeS005G015082P04
    q11EdgeS005G015082P04LogArgument_exact q11EdgeS005G015082P04AtanArgument_exact q11EdgeS005G015082P04LogValue_exact q11EdgeS005G015082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P04U = N3.frac (-32007963461916221) (390560945858605000) := by simp only [q11EdgeS005G015082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (390560945858605000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-32007963461916221 : Int) * 1 < (0 : Int) * 390560945858605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G015082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082P04LogValue.lo = N3.frac (151690560777) (1099511627776) := by simp only [q11EdgeS005G015082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082P04LogValue.hi = N3.frac (151690560779) (1099511627776) := by simp only [q11EdgeS005G015082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (151690560777 : Int) * (2199023255552 : Int) = (151690560777 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.lo) = N3.frac (151690560777) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (151690560779 : Int) * (2199023255552 : Int) = (151690560779 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.hi) = N3.frac (151690560779) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082P04AtanValue.lo = N3.frac (-21046285705) (274877906944) := by simp only [q11EdgeS005G015082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082P04AtanValue.hi = N3.frac (-42092571409) (549755813888) := by simp only [q11EdgeS005G015082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((151690560779 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2047332694773 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2047332694773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-32007963461916221 : Int) * (-2047332694773 : Int) * (858852602653457978973224960000 : Int) = (65530950088680658898290612833 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.hi) - (1 : Rat))) = N3.frac (65530950088680658898290612833) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (-21046285705 : Int) * (1341957191646028092145664 : Int) = (-109763530361373630921875 : Int) * 78112189171721 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082P04AtanValue.lo) = N3.frac (-109763530361373630921875) (1341957191646028092145664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((65530950088680658898290612833 : Int) * 1341957191646028092145664 + (-109763530361373630921875 : Int) * 858852602653457978973224960000) * (858852602653457978973224960000 : Int) = (-4717709342598464891709387167 : Int) * 858852602653457978973224960000 * 1341957191646028092145664 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P04AtanValue.lo)) = N3.frac (-4717709342598464891709387167) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((151690560777 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2047332694775 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2047332694775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (34354104106138319158928998400 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-32007963461916221 : Int) * (-2047332694775 : Int) * (34354104106138319158928998400 : Int) = (2621238003549786993008577811 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.lo) - (1 : Rat))) = N3.frac (2621238003549786993008577811) (34354104106138319158928998400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (-42092571409 : Int) * (2683914383292056184291328 : Int) = (-219527060717531922096875 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082P04AtanValue.hi) = N3.frac (-219527060717531922096875) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34354104106138319158928998400 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (34354104106138319158928998400 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2621238003549786993008577811 : Int) * 2683914383292056184291328 + (-219527060717531922096875 : Int) * 34354104106138319158928998400) * (34354104106138319158928998400 : Int) = (-188708373634621609831422189 : Int) * 34354104106138319158928998400 * 2683914383292056184291328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P04AtanValue.hi)) = N3.frac (-188708373634621609831422189) (34354104106138319158928998400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (858852602653457978973224960000 : Nat) := by decide +kernel
  have hInt79 : (-6039658334 : Int) * 858852602653457978973224960000 ≤ (-4717709342598464891709387167 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-4717709342598464891709387167 : Int) * 1099511627776 < ((-6039658334 : Int)+1) * 858852602653457978973224960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P04AtanValue.lo))) = N3.frac (-6039658334) 1099511627776 := root129_rdn_cert (-6039658334 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34354104106138319158928998400 : Nat) := by decide +kernel
  have hInt83 : ((-6039658331 : Int)-1) * 34354104106138319158928998400 < (-188708373634621609831422189 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-188708373634621609831422189 : Int) * 1099511627776 ≤ (-6039658331 : Int) * 34354104106138319158928998400 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P04AtanValue.hi))) = N3.frac (-6039658331) 1099511627776 := root129_rup_cert (-6039658331 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082P04.g.lo = N3.frac (-3019829167) (549755813888) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-6039658334 : Int) * 549755813888 = (-3019829167 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P04AtanValue.lo))) = q11EdgeS005G015082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082P04.g.hi = N3.frac (-6039658331) (1099511627776) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-6039658331 : Int) * 1099511627776 = (-6039658331 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P04AtanValue.hi))) = q11EdgeS005G015082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082P04.l.lo = N3.frac (151690560777) (2199023255552) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (151690560777 : Int) * 2199023255552 = (151690560777 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.lo) = q11EdgeS005G015082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082P04.l.hi = N3.frac (151690560779) (2199023255552) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (151690560779 : Int) * 2199023255552 = (151690560779 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P04LogValue.hi) = q11EdgeS005G015082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082P04.a.lo = N3.frac (-21046285705) (274877906944) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-21046285705 : Int) * 274877906944 = (-21046285705 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082P04AtanValue.lo = q11EdgeS005G015082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082P04.a.hi = N3.frac (-42092571409) (549755813888) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-42092571409 : Int) * 549755813888 = (-42092571409 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082P04AtanValue.hi = q11EdgeS005G015082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082P04_exact : edge (q11EdgeS005G015082X - pinnedEdge 4) q11EdgeS005G015082Y = q11EdgeS005G015082P04 := by
  rw [q11EdgeS005G015082P04U_exact]
  exact q11EdgeS005G015082P04AtU_exact

end Li2Lean.P0.Q11Data
end
