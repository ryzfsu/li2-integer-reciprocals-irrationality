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

def q11EdgeS005G015082E2U : Rat := ((-520209145785172471 : Rat) / 390560945858605000)
def q11EdgeS005G015082E2LogArgument : Rat := ((444696074880677635311890399216245841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082E2AtanArgument : Rat := ((-520209145785172471 : Rat) / 417227179750000000)
theorem q11EdgeS005G015082E2U_exact : q11EdgeS005G015082X - 2 = q11EdgeS005G015082E2U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 1 - (2 : Int) * 390560945858605000) * (390560945858605000 : Int) = (-520209145785172471 : Int) * 390560945858605000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X - (2 : Rat)) = N3.frac (-520209145785172471) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082E2U = N3.frac (-520209145785172471) (390560945858605000) := by simp only [q11EdgeS005G015082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-520209145785172471 : Int) * 390560945858605000 = (-520209145785172471 : Int) * 390560945858605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X - (2 : Rat)) = q11EdgeS005G015082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082E2LogArgument_exact : q11EdgeS005G015082E2U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082E2LogArgument := by
  have hBridge1 : q11EdgeS005G015082E2U = N3.frac (-520209145785172471) (390560945858605000) := by simp only [q11EdgeS005G015082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-520209145785172471 : Int) * (-520209145785172471 : Int) * (152537852429968186100652546025000000 : Int) = (270617555358538825249390399216245841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E2U * q11EdgeS005G015082E2U) = N3.frac (270617555358538825249390399216245841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2U ^ 2) = (q11EdgeS005G015082E2U * q11EdgeS005G015082E2U) := pow_two q11EdgeS005G015082E2U
  have hBridge8 : (q11EdgeS005G015082E2U ^ 2) = N3.frac (270617555358538825249390399216245841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((270617555358538825249390399216245841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (444696074880677635311890399216245841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082E2U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (444696074880677635311890399216245841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082E2LogArgument = N3.frac (444696074880677635311890399216245841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (444696074880677635311890399216245841 : Int) * 152537852429968186100652546025000000 = (444696074880677635311890399216245841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082E2U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082E2AtanArgument_exact : q11EdgeS005G015082E2U / q11EdgeS005G015082Y = q11EdgeS005G015082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G015082E2U = N3.frac (-520209145785172471) (390560945858605000) := by simp only [q11EdgeS005G015082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-520209145785172471 : Int) * 78112189171721 * (417227179750000000 : Int) = (-520209145785172471 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E2U / q11EdgeS005G015082Y) = N3.frac (-520209145785172471) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082E2AtanArgument = N3.frac (-520209145785172471) (417227179750000000) := by simp only [q11EdgeS005G015082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-520209145785172471 : Int) * 417227179750000000 = (-520209145785172471 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082E2U / q11EdgeS005G015082Y) = q11EdgeS005G015082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082E2LogK : Int := 2
def q11EdgeS005G015082E2LogDown : Rat := ((400678009891 : Rat) / 549755813888)
def q11EdgeS005G015082E2LogUp : Rat := ((801356019783 : Rat) / 1099511627776)
def q11EdgeS005G015082E2LogY : Rat := ((-149077803997 : Rat) / 950433823779)
theorem q11EdgeS005G015082E2LogK_exact : logRed q11EdgeS005G015082E2LogArgument = q11EdgeS005G015082E2LogK := by
  have hBridge1 : q11EdgeS005G015082E2LogArgument = N3.frac (444696074880677635311890399216245841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-48795682845232492723886969407684239 : Int) * 444696074880677635311890399216245841 + (142254845513572905324607141896205645 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082E2LogArgument.num = (444696074880677635311890399216245841 : Int) ∧ q11EdgeS005G015082E2LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (-48795682845232492723886969407684239) (142254845513572905324607141896205645) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 118 ≤ 444696074880677635311890399216245841 := by decide +kernel
  have hInt6 : (444696074880677635311890399216245841 : Nat) < 2 ^ (118 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 444696074880677635311890399216245841 = 118 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 152537852429968186100652546025000000 := by decide +kernel
  have hInt9 : (152537852429968186100652546025000000 : Nat) < 2 ^ (116 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 152537852429968186100652546025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (610151409719872744402610184100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (444696074880677635311890399216245841 : Int) * 1 * (610151409719872744402610184100000000 : Int) = (444696074880677635311890399216245841 : Int) * 152537852429968186100652546025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082E2LogArgument / pow2z (2 : Int)) = N3.frac (444696074880677635311890399216245841) (610151409719872744402610184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (610151409719872744402610184100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (444696074880677635311890399216245841 : Int) * 3 ≤ (4 : Int) * 610151409719872744402610184100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (610151409719872744402610184100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 610151409719872744402610184100000000 ≤ (444696074880677635311890399216245841 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G015082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (118 : Int) - 116 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 444696074880677635311890399216245841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G015082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G015082E2LogDown_exact : rdn (q11EdgeS005G015082E2LogArgument / pow2z q11EdgeS005G015082E2LogK) = q11EdgeS005G015082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G015082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G015082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E2LogArgument = N3.frac (444696074880677635311890399216245841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (610151409719872744402610184100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (444696074880677635311890399216245841 : Int) * 1 * (610151409719872744402610184100000000 : Int) = (444696074880677635311890399216245841 : Int) * 152537852429968186100652546025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E2LogArgument / pow2z q11EdgeS005G015082E2LogK) = N3.frac (444696074880677635311890399216245841) (610151409719872744402610184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (610151409719872744402610184100000000 : Nat) := by decide +kernel
  have hInt17 : (801356019782 : Int) * 610151409719872744402610184100000000 ≤ (444696074880677635311890399216245841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (444696074880677635311890399216245841 : Int) * 1099511627776 < ((801356019782 : Int)+1) * 610151409719872744402610184100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082E2LogArgument / pow2z q11EdgeS005G015082E2LogK)) = N3.frac (801356019782) 1099511627776 := root129_rdn_cert (801356019782 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082E2LogDown = N3.frac (400678009891) (549755813888) := by simp only [q11EdgeS005G015082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (801356019782 : Int) * 549755813888 = (400678009891 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082E2LogArgument / pow2z q11EdgeS005G015082E2LogK)) = q11EdgeS005G015082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082E2LogUp_exact : rup (q11EdgeS005G015082E2LogArgument / pow2z q11EdgeS005G015082E2LogK) = q11EdgeS005G015082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G015082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G015082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E2LogArgument = N3.frac (444696074880677635311890399216245841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (610151409719872744402610184100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (444696074880677635311890399216245841 : Int) * 1 * (610151409719872744402610184100000000 : Int) = (444696074880677635311890399216245841 : Int) * 152537852429968186100652546025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E2LogArgument / pow2z q11EdgeS005G015082E2LogK) = N3.frac (444696074880677635311890399216245841) (610151409719872744402610184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (610151409719872744402610184100000000 : Nat) := by decide +kernel
  have hInt17 : ((801356019783 : Int)-1) * 610151409719872744402610184100000000 < (444696074880677635311890399216245841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (444696074880677635311890399216245841 : Int) * 1099511627776 ≤ (801356019783 : Int) * 610151409719872744402610184100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082E2LogArgument / pow2z q11EdgeS005G015082E2LogK)) = N3.frac (801356019783) 1099511627776 := root129_rup_cert (801356019783 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082E2LogUp = N3.frac (801356019783) (1099511627776) := by simp only [q11EdgeS005G015082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (801356019783 : Int) * 1099511627776 = (801356019783 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082E2LogArgument / pow2z q11EdgeS005G015082E2LogK)) = q11EdgeS005G015082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082E2LogY_exact : logCoordinate q11EdgeS005G015082E2LogDown = q11EdgeS005G015082E2LogY := by
  have hBridge1 : q11EdgeS005G015082E2LogDown = N3.frac (400678009891) (549755813888) := by simp only [q11EdgeS005G015082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((400678009891 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-149077803997 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082E2LogDown - (1 : Rat)) = N3.frac (-149077803997) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((400678009891 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (950433823779 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082E2LogDown + (1 : Rat)) = N3.frac (950433823779) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-149077803997 : Int) * 549755813888 * (950433823779 : Int) = (-149077803997 : Int) * 549755813888 * (950433823779 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082E2LogDown - (1 : Rat)) / (q11EdgeS005G015082E2LogDown + (1 : Rat))) = N3.frac (-149077803997) (950433823779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082E2LogDown = ((q11EdgeS005G015082E2LogDown - (1 : Rat)) / (q11EdgeS005G015082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082E2LogDown = N3.frac (-149077803997) (950433823779) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-149077803997 : Int) * 950433823779 = (-149077803997 : Int) * 950433823779 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082E2LogDown = q11EdgeS005G015082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082E2LogH0 : Rat := ((77832049029486081211726226302689725565978207770309021060201408717288171205057292553879472176904968363156092940354079411364 : Rat) / 77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795)
def q11EdgeS005G015082E2LogH1 : Rat := ((28911490835657260606879559075773354545340376718019942996973207825631296738400029807671670136318841 : Rat) / 85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995)
def q11EdgeS005G015082E2LogH2 : Rat := ((19258074949867981875859414591719600263984917030649724814235161523958386464 : Rat) / 94595565017380886981588354048559650406965334391860547005220161025302726195)
def q11EdgeS005G015082E2LogH3 : Rat := ((3050387179995847187672033099538449306604323209805 : Rat) / 20943873414053463851486599117779515294491565406879)
def q11EdgeS005G015082E2LogH4 : Rat := ((375429137482073889882716 : Rat) / 3312189662404961161416417)
def q11EdgeS005G015082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082E2LogP1 : Rat := ((22224191644567949176009 : Rat) / 903324453383171225840841)
def q11EdgeS005G015082E2LogP2 : Rat := ((493914694254483845399674372404121302061168081 : Rat) / 815995068080005085122854511082318777707463587281)
def q11EdgeS005G015082E2LogP3 : Rat := ((10976854821179833130085002294052963637514046544501039768920001768729 : Rat) / 737108298836734184272117044534231042132197410845666600040676579417943321)
def q11EdgeS005G015082E2LogP4 : Rat := ((243951725200500257321808978260652601727311773565857624277856233499854117072864458133222561 : Rat) / 665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961)
def q11EdgeS005G015082E2LogP5 : Rat := ((5421629892878894224704795035085087083643418123842781869076997264184789505350958477602192266978586315867758739049 : Rat) / 601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201)
def q11EdgeS005G015082E2LogP6 : Rat := ((120491341765258946362930495097218836424768191597864198169468469270511064910289363171992790099579453308163468215525538884208488402275441 : Rat) / 543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041)
theorem q11EdgeS005G015082E2LogH6_exact : hsum (q11EdgeS005G015082E2LogY ^ 2) 6 0 = q11EdgeS005G015082E2LogH6 := by
  have hBridge1 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge8 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082E2LogH5_exact : hsum (q11EdgeS005G015082E2LogY ^ 2) 5 1 = q11EdgeS005G015082E2LogH5 := by
  have hBridge1 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge8 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22224191644567949176009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 903324453383171225840841 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH6)) = q11EdgeS005G015082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 5 0 q11EdgeS005G015082E2LogH6 q11EdgeS005G015082E2LogH5 q11EdgeS005G015082E2LogH6_exact hBridge32
theorem q11EdgeS005G015082E2LogH4_exact : hsum (q11EdgeS005G015082E2LogY ^ 2) 4 2 = q11EdgeS005G015082E2LogH4 := by
  have hBridge1 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge8 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E2LogH4 = N3.frac (375429137482073889882716) (3312189662404961161416417) := by simp only [q11EdgeS005G015082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9936568987214883484249251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22224191644567949176009 : Int) * (1 : Int) * (9936568987214883484249251 : Int) = (22224191644567949176009 : Int) * 903324453383171225840841 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH5) = N3.frac (22224191644567949176009) (9936568987214883484249251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9936568987214883484249251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3312189662404961161416417 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9936568987214883484249251 + (22224191644567949176009 : Int) * 9) * (3312189662404961161416417 : Int) = (375429137482073889882716 : Int) * 9 * 9936568987214883484249251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH5)) = N3.frac (375429137482073889882716) (3312189662404961161416417) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3312189662404961161416417 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3312189662404961161416417 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (375429137482073889882716 : Int) * 3312189662404961161416417 = (375429137482073889882716 : Int) * 3312189662404961161416417 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH5)) = q11EdgeS005G015082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 4 1 q11EdgeS005G015082E2LogH5 q11EdgeS005G015082E2LogH4 q11EdgeS005G015082E2LogH5_exact hBridge32
theorem q11EdgeS005G015082E2LogH3_exact : hsum (q11EdgeS005G015082E2LogY ^ 2) 3 3 = q11EdgeS005G015082E2LogH3 := by
  have hBridge1 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge8 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E2LogH3 = N3.frac (3050387179995847187672033099538449306604323209805) (20943873414053463851486599117779515294491565406879) := by simp only [q11EdgeS005G015082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E2LogH4 = N3.frac (375429137482073889882716) (3312189662404961161416417) := by simp only [q11EdgeS005G015082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3312189662404961161416417 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2991981916293351978783799873968502184927366486697 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22224191644567949176009 : Int) * (375429137482073889882716 : Int) * (2991981916293351978783799873968502184927366486697 : Int) = (8343609100356458412604746509992445953850960444 : Int) * 903324453383171225840841 * 3312189662404961161416417 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH4) = N3.frac (8343609100356458412604746509992445953850960444) (2991981916293351978783799873968502184927366486697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2991981916293351978783799873968502184927366486697 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20943873414053463851486599117779515294491565406879 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2991981916293351978783799873968502184927366486697 + (8343609100356458412604746509992445953850960444 : Int) * 7) * (20943873414053463851486599117779515294491565406879 : Int) = (3050387179995847187672033099538449306604323209805 : Int) * 7 * 2991981916293351978783799873968502184927366486697 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH4)) = N3.frac (3050387179995847187672033099538449306604323209805) (20943873414053463851486599117779515294491565406879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20943873414053463851486599117779515294491565406879 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20943873414053463851486599117779515294491565406879 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3050387179995847187672033099538449306604323209805 : Int) * 20943873414053463851486599117779515294491565406879 = (3050387179995847187672033099538449306604323209805 : Int) * 20943873414053463851486599117779515294491565406879 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH4)) = q11EdgeS005G015082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 3 2 q11EdgeS005G015082E2LogH4 q11EdgeS005G015082E2LogH3 q11EdgeS005G015082E2LogH4_exact hBridge32
theorem q11EdgeS005G015082E2LogH2_exact : hsum (q11EdgeS005G015082E2LogY ^ 2) 2 4 = q11EdgeS005G015082E2LogH2 := by
  have hBridge1 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge8 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E2LogH2 = N3.frac (19258074949867981875859414591719600263984917030649724814235161523958386464) (94595565017380886981588354048559650406965334391860547005220161025302726195) := by simp only [q11EdgeS005G015082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E2LogH3 = N3.frac (3050387179995847187672033099538449306604323209805) (20943873414053463851486599117779515294491565406879) := by simp only [q11EdgeS005G015082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20943873414053463851486599117779515294491565406879 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18919113003476177396317670809711930081393066878372109401044032205060545239 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22224191644567949176009 : Int) * (3050387179995847187672033099538449306604323209805 : Int) * (18919113003476177396317670809711930081393066878372109401044032205060545239 : Int) = (67792389278360895908348756401534036518370030455523082638225863779568245 : Int) * 903324453383171225840841 * 20943873414053463851486599117779515294491565406879 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH3) = N3.frac (67792389278360895908348756401534036518370030455523082638225863779568245) (18919113003476177396317670809711930081393066878372109401044032205060545239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18919113003476177396317670809711930081393066878372109401044032205060545239 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (94595565017380886981588354048559650406965334391860547005220161025302726195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18919113003476177396317670809711930081393066878372109401044032205060545239 + (67792389278360895908348756401534036518370030455523082638225863779568245 : Int) * 5) * (94595565017380886981588354048559650406965334391860547005220161025302726195 : Int) = (19258074949867981875859414591719600263984917030649724814235161523958386464 : Int) * 5 * 18919113003476177396317670809711930081393066878372109401044032205060545239 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH3)) = N3.frac (19258074949867981875859414591719600263984917030649724814235161523958386464) (94595565017380886981588354048559650406965334391860547005220161025302726195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94595565017380886981588354048559650406965334391860547005220161025302726195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (94595565017380886981588354048559650406965334391860547005220161025302726195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19258074949867981875859414591719600263984917030649724814235161523958386464 : Int) * 94595565017380886981588354048559650406965334391860547005220161025302726195 = (19258074949867981875859414591719600263984917030649724814235161523958386464 : Int) * 94595565017380886981588354048559650406965334391860547005220161025302726195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH3)) = q11EdgeS005G015082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 2 3 q11EdgeS005G015082E2LogH3 q11EdgeS005G015082E2LogH2 q11EdgeS005G015082E2LogH3_exact hBridge32
theorem q11EdgeS005G015082E2LogH1_exact : hsum (q11EdgeS005G015082E2LogY ^ 2) 1 5 = q11EdgeS005G015082E2LogH1 := by
  have hBridge1 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge8 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E2LogH1 = N3.frac (28911490835657260606879559075773354545340376718019942996973207825631296738400029807671670136318841) (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995) := by simp only [q11EdgeS005G015082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E2LogH2 = N3.frac (19258074949867981875859414591719600263984917030649724814235161523958386464) (94595565017380886981588354048559650406965334391860547005220161025302726195) := by simp only [q11EdgeS005G015082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (94595565017380886981588354048559650406965334391860547005220161025302726195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22224191644567949176009 : Int) * (19258074949867981875859414591719600263984917030649724814235161523958386464 : Int) * (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 : Int) = (427995148391319329507915331377752512423966045338903998613786271197893738838038693120233979142176 : Int) * 903324453383171225840841 * 94595565017380886981588354048559650406965334391860547005220161025302726195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH2) = N3.frac (427995148391319329507915331377752512423966045338903998613786271197893738838038693120233979142176) (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 + (427995148391319329507915331377752512423966045338903998613786271197893738838038693120233979142176 : Int) * 3) * (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 : Int) = (28911490835657260606879559075773354545340376718019942996973207825631296738400029807671670136318841 : Int) * 3 * 85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH2)) = N3.frac (28911490835657260606879559075773354545340376718019942996973207825631296738400029807671670136318841) (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28911490835657260606879559075773354545340376718019942996973207825631296738400029807671670136318841 : Int) * 85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 = (28911490835657260606879559075773354545340376718019942996973207825631296738400029807671670136318841 : Int) * 85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH2)) = q11EdgeS005G015082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 1 4 q11EdgeS005G015082E2LogH2 q11EdgeS005G015082E2LogH1 q11EdgeS005G015082E2LogH2_exact hBridge32
theorem q11EdgeS005G015082E2LogH0_exact : hsum (q11EdgeS005G015082E2LogY ^ 2) 0 6 = q11EdgeS005G015082E2LogH0 := by
  have hBridge1 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge8 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E2LogH0 = N3.frac (77832049029486081211726226302689725565978207770309021060201408717288171205057292553879472176904968363156092940354079411364) (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795) := by simp only [q11EdgeS005G015082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E2LogH1 = N3.frac (28911490835657260606879559075773354545340376718019942996973207825631296738400029807671670136318841) (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995) := by simp only [q11EdgeS005G015082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22224191644567949176009 : Int) * (28911490835657260606879559075773354545340376718019942996973207825631296738400029807671670136318841 : Int) * (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 : Int) = (642534513061816925824646361723821969778193733700894843166125357017430557364051201913824124697389690872699742450451885569 : Int) * 903324453383171225840841 * 85450487061797823832114931233186806098749232018043116995078264663300208998685973343654308471529995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH1) = N3.frac (642534513061816925824646361723821969778193733700894843166125357017430557364051201913824124697389690872699742450451885569) (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 + (642534513061816925824646361723821969778193733700894843166125357017430557364051201913824124697389690872699742450451885569 : Int) * 1) * (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 : Int) = (77832049029486081211726226302689725565978207770309021060201408717288171205057292553879472176904968363156092940354079411364 : Int) * 1 * 77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH1)) = N3.frac (77832049029486081211726226302689725565978207770309021060201408717288171205057292553879472176904968363156092940354079411364) (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (77832049029486081211726226302689725565978207770309021060201408717288171205057292553879472176904968363156092940354079411364 : Int) * 77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 = (77832049029486081211726226302689725565978207770309021060201408717288171205057292553879472176904968363156092940354079411364 : Int) * 77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082E2LogY ^ 2) * q11EdgeS005G015082E2LogH1)) = q11EdgeS005G015082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 0 5 q11EdgeS005G015082E2LogH1 q11EdgeS005G015082E2LogH0 q11EdgeS005G015082E2LogH1_exact hBridge32
theorem q11EdgeS005G015082E2LogP0_exact : (q11EdgeS005G015082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082E2LogP0 := by
  have hBridge1 : q11EdgeS005G015082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082E2LogP1_exact : (q11EdgeS005G015082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082E2LogP1 := by
  have hBridge1 : q11EdgeS005G015082E2LogP1 = N3.frac (22224191644567949176009) (903324453383171225840841) := by simp only [q11EdgeS005G015082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge10 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (22224191644567949176009 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 1 * 903324453383171225840841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E2LogP0 * (q11EdgeS005G015082E2LogY ^ 2)) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22224191644567949176009 : Int) * 903324453383171225840841 = (22224191644567949176009 : Int) * 903324453383171225840841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E2LogP0 * (q11EdgeS005G015082E2LogY ^ 2)) = q11EdgeS005G015082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 0 q11EdgeS005G015082E2LogP0 q11EdgeS005G015082E2LogP1 q11EdgeS005G015082E2LogP0_exact hBridge19
theorem q11EdgeS005G015082E2LogP2_exact : (q11EdgeS005G015082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082E2LogP2 := by
  have hBridge1 : q11EdgeS005G015082E2LogP2 = N3.frac (493914694254483845399674372404121302061168081) (815995068080005085122854511082318777707463587281) := by simp only [q11EdgeS005G015082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E2LogP1 = N3.frac (22224191644567949176009) (903324453383171225840841) := by simp only [q11EdgeS005G015082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge10 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge9.trans hBridge8
  have hInt11 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (815995068080005085122854511082318777707463587281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22224191644567949176009 : Int) * (22224191644567949176009 : Int) * (815995068080005085122854511082318777707463587281 : Int) = (493914694254483845399674372404121302061168081 : Int) * 903324453383171225840841 * 903324453383171225840841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E2LogP1 * (q11EdgeS005G015082E2LogY ^ 2)) = N3.frac (493914694254483845399674372404121302061168081) (815995068080005085122854511082318777707463587281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (815995068080005085122854511082318777707463587281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (815995068080005085122854511082318777707463587281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (493914694254483845399674372404121302061168081 : Int) * 815995068080005085122854511082318777707463587281 = (493914694254483845399674372404121302061168081 : Int) * 815995068080005085122854511082318777707463587281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E2LogP1 * (q11EdgeS005G015082E2LogY ^ 2)) = q11EdgeS005G015082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 1 q11EdgeS005G015082E2LogP1 q11EdgeS005G015082E2LogP2 q11EdgeS005G015082E2LogP1_exact hBridge19
theorem q11EdgeS005G015082E2LogP3_exact : (q11EdgeS005G015082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082E2LogP3 := by
  have hBridge1 : q11EdgeS005G015082E2LogP3 = N3.frac (10976854821179833130085002294052963637514046544501039768920001768729) (737108298836734184272117044534231042132197410845666600040676579417943321) := by simp only [q11EdgeS005G015082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E2LogP2 = N3.frac (493914694254483845399674372404121302061168081) (815995068080005085122854511082318777707463587281) := by simp only [q11EdgeS005G015082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge10 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge9.trans hBridge8
  have hInt11 : (815995068080005085122854511082318777707463587281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (737108298836734184272117044534231042132197410845666600040676579417943321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (493914694254483845399674372404121302061168081 : Int) * (22224191644567949176009 : Int) * (737108298836734184272117044534231042132197410845666600040676579417943321 : Int) = (10976854821179833130085002294052963637514046544501039768920001768729 : Int) * 815995068080005085122854511082318777707463587281 * 903324453383171225840841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E2LogP2 * (q11EdgeS005G015082E2LogY ^ 2)) = N3.frac (10976854821179833130085002294052963637514046544501039768920001768729) (737108298836734184272117044534231042132197410845666600040676579417943321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737108298836734184272117044534231042132197410845666600040676579417943321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (737108298836734184272117044534231042132197410845666600040676579417943321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10976854821179833130085002294052963637514046544501039768920001768729 : Int) * 737108298836734184272117044534231042132197410845666600040676579417943321 = (10976854821179833130085002294052963637514046544501039768920001768729 : Int) * 737108298836734184272117044534231042132197410845666600040676579417943321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E2LogP2 * (q11EdgeS005G015082E2LogY ^ 2)) = q11EdgeS005G015082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 2 q11EdgeS005G015082E2LogP2 q11EdgeS005G015082E2LogP3 q11EdgeS005G015082E2LogP2_exact hBridge19
theorem q11EdgeS005G015082E2LogP4_exact : (q11EdgeS005G015082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082E2LogP4 := by
  have hBridge1 : q11EdgeS005G015082E2LogP4 = N3.frac (243951725200500257321808978260652601727311773565857624277856233499854117072864458133222561) (665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961) := by simp only [q11EdgeS005G015082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E2LogP3 = N3.frac (10976854821179833130085002294052963637514046544501039768920001768729) (737108298836734184272117044534231042132197410845666600040676579417943321) := by simp only [q11EdgeS005G015082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge10 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge9.trans hBridge8
  have hInt11 : (737108298836734184272117044534231042132197410845666600040676579417943321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10976854821179833130085002294052963637514046544501039768920001768729 : Int) * (22224191644567949176009 : Int) * (665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961 : Int) = (243951725200500257321808978260652601727311773565857624277856233499854117072864458133222561 : Int) * 737108298836734184272117044534231042132197410845666600040676579417943321 * 903324453383171225840841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E2LogP3 * (q11EdgeS005G015082E2LogY ^ 2)) = N3.frac (243951725200500257321808978260652601727311773565857624277856233499854117072864458133222561) (665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (243951725200500257321808978260652601727311773565857624277856233499854117072864458133222561 : Int) * 665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961 = (243951725200500257321808978260652601727311773565857624277856233499854117072864458133222561 : Int) * 665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E2LogP3 * (q11EdgeS005G015082E2LogY ^ 2)) = q11EdgeS005G015082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 3 q11EdgeS005G015082E2LogP3 q11EdgeS005G015082E2LogP4 q11EdgeS005G015082E2LogP3_exact hBridge19
theorem q11EdgeS005G015082E2LogP5_exact : (q11EdgeS005G015082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082E2LogP5 := by
  have hBridge1 : q11EdgeS005G015082E2LogP5 = N3.frac (5421629892878894224704795035085087083643418123842781869076997264184789505350958477602192266978586315867758739049) (601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201) := by simp only [q11EdgeS005G015082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E2LogP4 = N3.frac (243951725200500257321808978260652601727311773565857624277856233499854117072864458133222561) (665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961) := by simp only [q11EdgeS005G015082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge10 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge9.trans hBridge8
  have hInt11 : (665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (243951725200500257321808978260652601727311773565857624277856233499854117072864458133222561 : Int) * (22224191644567949176009 : Int) * (601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201 : Int) = (5421629892878894224704795035085087083643418123842781869076997264184789505350958477602192266978586315867758739049 : Int) * 665847951130892133756739723894962125444799210530206106455155309064676953236514078002501104972961 * 903324453383171225840841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E2LogP4 * (q11EdgeS005G015082E2LogY ^ 2)) = N3.frac (5421629892878894224704795035085087083643418123842781869076997264184789505350958477602192266978586315867758739049) (601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5421629892878894224704795035085087083643418123842781869076997264184789505350958477602192266978586315867758739049 : Int) * 601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201 = (5421629892878894224704795035085087083643418123842781869076997264184789505350958477602192266978586315867758739049 : Int) * 601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E2LogP4 * (q11EdgeS005G015082E2LogY ^ 2)) = q11EdgeS005G015082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 4 q11EdgeS005G015082E2LogP4 q11EdgeS005G015082E2LogP5 q11EdgeS005G015082E2LogP4_exact hBridge19
theorem q11EdgeS005G015082E2LogP6_exact : (q11EdgeS005G015082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082E2LogP6 := by
  have hBridge1 : q11EdgeS005G015082E2LogP6 = N3.frac (120491341765258946362930495097218836424768191597864198169468469270511064910289363171992790099579453308163468215525538884208488402275441) (543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041) := by simp only [q11EdgeS005G015082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E2LogP5 = N3.frac (5421629892878894224704795035085087083643418123842781869076997264184789505350958477602192266978586315867758739049) (601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201) := by simp only [q11EdgeS005G015082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge10 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge9.trans hBridge8
  have hInt11 : (601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5421629892878894224704795035085087083643418123842781869076997264184789505350958477602192266978586315867758739049 : Int) * (22224191644567949176009 : Int) * (543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041 : Int) = (120491341765258946362930495097218836424768191597864198169468469270511064910289363171992790099579453308163468215525538884208488402275441 : Int) * 601476736491617643786246077462071976074285823661881502989885324885226550501505776768563491315903210433377089853794500201 * 903324453383171225840841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E2LogP5 * (q11EdgeS005G015082E2LogY ^ 2)) = N3.frac (120491341765258946362930495097218836424768191597864198169468469270511064910289363171992790099579453308163468215525538884208488402275441) (543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (120491341765258946362930495097218836424768191597864198169468469270511064910289363171992790099579453308163468215525538884208488402275441 : Int) * 543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041 = (120491341765258946362930495097218836424768191597864198169468469270511064910289363171992790099579453308163468215525538884208488402275441 : Int) * 543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E2LogP5 * (q11EdgeS005G015082E2LogY ^ 2)) = q11EdgeS005G015082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2LogY ^ 2) 5 q11EdgeS005G015082E2LogP5 q11EdgeS005G015082E2LogP6 q11EdgeS005G015082E2LogP5_exact hBridge19
def q11EdgeS005G015082E2LogPositive : QI := ⟨((294113393673 : Rat) / 274877906944), ((294113393713 : Rat) / 274877906944)⟩
theorem q11EdgeS005G015082E2LogPositive_exact : logPos q11EdgeS005G015082E2LogArgument q11EdgeS005G015082E2LogK = q11EdgeS005G015082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082E2LogArgument q11EdgeS005G015082E2LogK q11EdgeS005G015082E2LogDown q11EdgeS005G015082E2LogUp q11EdgeS005G015082E2LogY q11EdgeS005G015082E2LogH0 q11EdgeS005G015082E2LogP6 q11EdgeS005G015082E2LogPositive
    q11EdgeS005G015082E2LogDown_exact q11EdgeS005G015082E2LogUp_exact q11EdgeS005G015082E2LogY_exact q11EdgeS005G015082E2LogH0_exact q11EdgeS005G015082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E2LogDown = N3.frac (400678009891) (549755813888) := by simp only [q11EdgeS005G015082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082E2LogUp = N3.frac (801356019783) (1099511627776) := by simp only [q11EdgeS005G015082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082E2LogY = N3.frac (-149077803997) (950433823779) := by simp only [q11EdgeS005G015082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082E2LogH0 = N3.frac (77832049029486081211726226302689725565978207770309021060201408717288171205057292553879472176904968363156092940354079411364) (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795) := by simp only [q11EdgeS005G015082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082E2LogP6 = N3.frac (120491341765258946362930495097218836424768191597864198169468469270511064910289363171992790099579453308163468215525538884208488402275441) (543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041) := by simp only [q11EdgeS005G015082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (400678009891 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (950433823779 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-149077803997 : Int) * 1 < (0 : Int) * 950433823779 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G015082E2LogY) = N3.frac (149077803997) (950433823779) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-149077803997) (950433823779))
  have hInt18 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-149077803997 : Int) * (77832049029486081211726226302689725565978207770309021060201408717288171205057292553879472176904968363156092940354079411364 : Int) * (73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305 : Int) = (-11603030949902620088521346622776844901830619149555470637733650746099173172274110354502731515150453783738069939678420862266695526421908 : Int) * 950433823779 * 77189514516424264285901579940965903596200014036608126217035283360270740647693241351965648052207578672283393197903627525795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogH0) = N3.frac (-11603030949902620088521346622776844901830619149555470637733650746099173172274110354502731515150453783738069939678420862266695526421908) (73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-11603030949902620088521346622776844901830619149555470637733650746099173172274110354502731515150453783738069939678420862266695526421908 : Int) * (73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305 : Int) = (-23206061899805240177042693245553689803661238299110941275467301492198346344548220709005463030300907567476139879356841724533391052843816 : Int) * 1 * 73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogH0)) = N3.frac (-23206061899805240177042693245553689803661238299110941275467301492198346344548220709005463030300907567476139879356841724533391052843816) (73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (516397920888956871436264999548770230519462954868450156869891224739657011040493866305829215874612081160346994513205414357912313591662481363674321213562285939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (149077803997 : Int) * (120491341765258946362930495097218836424768191597864198169468469270511064910289363171992790099579453308163468215525538884208488402275441 : Int) * (516397920888956871436264999548770230519462954868450156869891224739657011040493866305829215874612081160346994513205414357912313591662481363674321213562285939 : Int) = (17962584631016813189843688374637359156347996703186541178531586651580866106715862071508291362362267852402806754669855638127835112518065882204737677 : Int) * 950433823779 * 543328644213984225594601222236359614905391277154864418126091713193830188914162989695807834167932151067321442359656018638701450203034337568509041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) = N3.frac (17962584631016813189843688374637359156347996703186541178531586651580866106715862071508291362362267852402806754669855638127835112518065882204737677) (516397920888956871436264999548770230519462954868450156869891224739657011040493866305829215874612081160346994513205414357912313591662481363674321213562285939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (950433823779 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-149077803997 : Int) * (-149077803997 : Int) * (903324453383171225840841 : Int) = (22224191644567949176009 : Int) * 950433823779 * 950433823779 := by decide +kernel
  have hBridge37 : (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) = N3.frac (22224191644567949176009) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G015082E2LogY ^ 2) = (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogY) := pow_two q11EdgeS005G015082E2LogY
  have hBridge39 : (q11EdgeS005G015082E2LogY ^ 2) = N3.frac (22224191644567949176009) (903324453383171225840841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 903324453383171225840841 - (22224191644567949176009 : Int) * 1) * (903324453383171225840841 : Int) = (881100261738603276664832 : Int) * 1 * 903324453383171225840841 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2)) = N3.frac (881100261738603276664832) (903324453383171225840841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (516397920888956871436264999548770230519462954868450156869891224739657011040493866305829215874612081160346994513205414357912313591662481363674321213562285939 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (903324453383171225840841 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (503693154273030317824563428594025973375047584995484920136536111842315225759601320855526143757842242422692042091075135100815679828719042679229731672558665728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (881100261738603276664832 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (17962584631016813189843688374637359156347996703186541178531586651580866106715862071508291362362267852402806754669855638127835112518065882204737677 : Int) * 903324453383171225840841 * (503693154273030317824563428594025973375047584995484920136536111842315225759601320855526143757842242422692042091075135100815679828719042679229731672558665728 : Int) = (17962584631016813189843688374637359156347996703186541178531586651580866106715862071508291362362267852402806754669855638127835112518065882204737677 : Int) * 516397920888956871436264999548770230519462954868450156869891224739657011040493866305829215874612081160346994513205414357912313591662481363674321213562285939 * (881100261738603276664832 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) / ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2))) = N3.frac (17962584631016813189843688374637359156347996703186541178531586651580866106715862071508291362362267852402806754669855638127835112518065882204737677) (503693154273030317824563428594025973375047584995484920136536111842315225759601320855526143757842242422692042091075135100815679828719042679229731672558665728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (503693154273030317824563428594025973375047584995484920136536111842315225759601320855526143757842242422692042091075135100815679828719042679229731672558665728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (251846577136515158912281714297012986687523792497742460068268055921157612879800660427763071878921121211346021045537567550407839914359521339614865836279332864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (17962584631016813189843688374637359156347996703186541178531586651580866106715862071508291362362267852402806754669855638127835112518065882204737677 : Int) * (251846577136515158912281714297012986687523792497742460068268055921157612879800660427763071878921121211346021045537567550407839914359521339614865836279332864 : Int) = (17962584631016813189843688374637359156347996703186541178531586651580866106715862071508291362362267852402806754669855638127835112518065882204737677 : Int) * 1 * 503693154273030317824563428594025973375047584995484920136536111842315225759601320855526143757842242422692042091075135100815679828719042679229731672558665728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) / ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2)))) = N3.frac (17962584631016813189843688374637359156347996703186541178531586651580866106715862071508291362362267852402806754669855638127835112518065882204737677) (251846577136515158912281714297012986687523792497742460068268055921157612879800660427763071878921121211346021045537567550407839914359521339614865836279332864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G015082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G015082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G015082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G015082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((801356019783 : Int) * 549755813888 - (400678009891 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G015082E2LogUp - q11EdgeS005G015082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (801356019782 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (400678009891 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (801356019782 : Int) = (1 : Int) * 1099511627776 * (400678009891 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082E2LogUp - q11EdgeS005G015082E2LogDown) / q11EdgeS005G015082E2LogDown) = N3.frac (1) (801356019782) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (251846577136515158912281714297012986687523792497742460068268055921157612879800660427763071878921121211346021045537567550407839914359521339614865836279332864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-23206061899805240177042693245553689803661238299110941275467301492198346344548220709005463030300907567476139879356841724533391052843816 : Int) * 251846577136515158912281714297012986687523792497742460068268055921157612879800660427763071878921121211346021045537567550407839914359521339614865836279332864 - (17962584631016813189843688374637359156347996703186541178531586651580866106715862071508291362362267852402806754669855638127835112518065882204737677 : Int) * 73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305) * (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 : Int) = (-30670300827676534573206077970843065778132830344638655521613262957914578437386679298061812016038403573599612450343934653922243509032473123710191946227037824013 : Int) * 73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305 * 251846577136515158912281714297012986687523792497742460068268055921157612879800660427763071878921121211346021045537567550407839914359521339614865836279332864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) / ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2))))) = N3.frac (-30670300827676534573206077970843065778132830344638655521613262957914578437386679298061812016038403573599612450343934653922243509032473123710191946227037824013) (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G015082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-30670300827676534573206077970843065778132830344638655521613262957914578437386679298061812016038403573599612450343934653922243509032473123710191946227037824013 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640) * (9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000 : Int) = (9893998406098044491506576028297831245685977551513101902200944899997095773832740586809359568440349948757066921863583037527387520943702237617592039826412091454114790813694851 : Int) * 96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) / ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2))))) + ((q11EdgeS005G015082E2LogK : Rat) * L2.lo)) = N3.frac (9893998406098044491506576028297831245685977551513101902200944899997095773832740586809359568440349948757066921863583037527387520943702237617592039826412091454114790813694851) (9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (251846577136515158912281714297012986687523792497742460068268055921157612879800660427763071878921121211346021045537567550407839914359521339614865836279332864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-23206061899805240177042693245553689803661238299110941275467301492198346344548220709005463030300907567476139879356841724533391052843816 : Int) * 251846577136515158912281714297012986687523792497742460068268055921157612879800660427763071878921121211346021045537567550407839914359521339614865836279332864 + (17962584631016813189843688374637359156347996703186541178531586651580866106715862071508291362362267852402806754669855638127835112518065882204737677 : Int) * 73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305) * (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 : Int) = (-30670300813845344407323131814663425729662063794250698060159626250445256715669412395890598220977019224580666203993773452826454667674040087071281216929389812723 : Int) * 73363525437489741603506305503749668841598266514906934287841102413060892086479490473963434456113392419741273322204503596076298806879305 * 251846577136515158912281714297012986687523792497742460068268055921157612879800660427763071878921121211346021045537567550407839914359521339614865836279332864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) / ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2))))) = N3.frac (-30670300813845344407323131814663425729662063794250698060159626250445256715669412395890598220977019224580666203993773452826454667674040087071281216929389812723) (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (801356019782 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-30670300813845344407323131814663425729662063794250698060159626250445256715669412395890598220977019224580666203993773452826454667674040087071281216929389812723 : Int) * 801356019782 + (1 : Int) * 96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640) * (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 : Int) = (-30670300813724348333413391322174766460131802175161228072683728453613295658910878041419680608678619292232949121992978672525552672063520241709513369968413449203 : Int) * 96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 * 801356019782 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) / ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2))))) + ((q11EdgeS005G015082E2LogUp - q11EdgeS005G015082E2LogDown) / q11EdgeS005G015082E2LogDown)) = N3.frac (-30670300813724348333413391322174766460131802175161228072683728453613295658910878041419680608678619292232949121992978672525552672063520241709513369968413449203) (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G015082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-30670300813724348333413391322174766460131802175161228072683728453613295658910878041419680608678619292232949121992978672525552672063520241709513369968413449203 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640) * (9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000 : Int) = (9893998407428628658985767666582840247452514749530806622572088987266358514228130874180177016987449137551779073743630382186184524992432783521226360370910650093784537851004029 : Int) * 96960932197558336181228460004349999874696660111630847126283201529645680958723254264688782673384631666368218102531963506907018367028415715751723346967543152640 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) / ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2))))) + ((q11EdgeS005G015082E2LogUp - q11EdgeS005G015082E2LogDown) / q11EdgeS005G015082E2LogDown)) + ((q11EdgeS005G015082E2LogK : Rat) * L2.hi)) = N3.frac (9893998407428628658985767666582840247452514749530806622572088987266358514228130874180177016987449137551779073743630382186184524992432783521226360370910650093784537851004029) (9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1176453574692 : Int) * 9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000 ≤ (9893998406098044491506576028297831245685977551513101902200944899997095773832740586809359568440349948757066921863583037527387520943702237617592039826412091454114790813694851 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (9893998406098044491506576028297831245685977551513101902200944899997095773832740586809359568440349948757066921863583037527387520943702237617592039826412091454114790813694851 : Int) * 1099511627776 < ((1176453574692 : Int)+1) * 9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) / ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2))))) + ((q11EdgeS005G015082E2LogK : Rat) * L2.lo))) = N3.frac (1176453574692) 1099511627776 := root129_rdn_cert (1176453574692 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1176453574852 : Int)-1) * 9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000 < (9893998407428628658985767666582840247452514749530806622572088987266358514228130874180177016987449137551779073743630382186184524992432783521226360370910650093784537851004029 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (9893998407428628658985767666582840247452514749530806622572088987266358514228130874180177016987449137551779073743630382186184524992432783521226360370910650093784537851004029 : Int) * 1099511627776 ≤ (1176453574852 : Int) * 9246915073161920183298917770800590503186861048853954994800872948612754913208318163365247981394255797039815721753307676974012219145623752188846907326464000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) / ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2))))) + ((q11EdgeS005G015082E2LogUp - q11EdgeS005G015082E2LogDown) / q11EdgeS005G015082E2LogDown)) + ((q11EdgeS005G015082E2LogK : Rat) * L2.hi))) = N3.frac (1176453574852) 1099511627776 := root129_rup_cert (1176453574852 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G015082E2LogPositive.lo = N3.frac (294113393673) (274877906944) := by simp only [q11EdgeS005G015082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G015082E2LogPositive.hi = N3.frac (294113393713) (274877906944) := by simp only [q11EdgeS005G015082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1176453574692 : Int) * 274877906944 = (294113393673 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) / ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2))))) + ((q11EdgeS005G015082E2LogK : Rat) * L2.lo))) = q11EdgeS005G015082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1176453574852 : Int) * 274877906944 = (294113393713 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G015082E2LogY * q11EdgeS005G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082E2LogY) * q11EdgeS005G015082E2LogP6) / ((1 : Rat) - (q11EdgeS005G015082E2LogY ^ 2))))) + ((q11EdgeS005G015082E2LogUp - q11EdgeS005G015082E2LogDown) / q11EdgeS005G015082E2LogDown)) + ((q11EdgeS005G015082E2LogK : Rat) * L2.hi))) = q11EdgeS005G015082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G015082E2LogValue : QI := ⟨((294113393673 : Rat) / 274877906944), ((294113393713 : Rat) / 274877906944)⟩
theorem q11EdgeS005G015082E2LogValue_exact : logI q11EdgeS005G015082E2LogArgument = q11EdgeS005G015082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082E2LogArgument q11EdgeS005G015082E2LogK q11EdgeS005G015082E2LogPositive q11EdgeS005G015082E2LogValue q11EdgeS005G015082E2LogK_exact q11EdgeS005G015082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E2LogArgument = N3.frac (444696074880677635311890399216245841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (444696074880677635311890399216245841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082E2LogPositive.lo = N3.frac (294113393673) (274877906944) := by simp only [q11EdgeS005G015082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082E2LogPositive.hi = N3.frac (294113393713) (274877906944) := by simp only [q11EdgeS005G015082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082E2LogValue.lo = N3.frac (294113393673) (274877906944) := by simp only [q11EdgeS005G015082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082E2LogValue.hi = N3.frac (294113393713) (274877906944) := by simp only [q11EdgeS005G015082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (294113393673 : Int) * 274877906944 = (294113393673 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082E2LogPositive.lo = q11EdgeS005G015082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (294113393713 : Int) * 274877906944 = (294113393713 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082E2LogPositive.hi = q11EdgeS005G015082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082E2AtanMagnitude : Rat := ((520209145785172471 : Rat) / 417227179750000000)
def q11EdgeS005G015082E2AtanReduced : Rat := ((417227179750000000 : Rat) / 520209145785172471)
def q11EdgeS005G015082E2AtanRatio : Rat := ((108281281644482587 : Rat) / 3332518122390689884)
def q11EdgeS005G015082E2AtanDown : Rat := ((2232855979 : Rat) / 68719476736)
def q11EdgeS005G015082E2AtanUp : Rat := ((35725695665 : Rat) / 1099511627776)
def q11EdgeS005G015082E2AtanIndex : Nat := 3
theorem q11EdgeS005G015082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082E2AtanArgument = q11EdgeS005G015082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082E2AtanArgument = N3.frac (-520209145785172471) (417227179750000000) := by simp only [q11EdgeS005G015082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-520209145785172471 : Int) * 1 < (0 : Int) * 417227179750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G015082E2AtanArgument) = N3.frac (520209145785172471) (417227179750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-520209145785172471) (417227179750000000))
  have hBridge8 : q11EdgeS005G015082E2AtanMagnitude = N3.frac (520209145785172471) (417227179750000000) := by simp only [q11EdgeS005G015082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (520209145785172471 : Int) * 417227179750000000 = (520209145785172471 : Int) * 417227179750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G015082E2AtanArgument) = q11EdgeS005G015082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G015082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082E2AtanMagnitude = q11EdgeS005G015082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G015082E2AtanMagnitude = N3.frac (520209145785172471) (417227179750000000) := by simp only [q11EdgeS005G015082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 417227179750000000 < (520209145785172471 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G015082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (520209145785172471 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (520209145785172471 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 417227179750000000 * (520209145785172471 : Int) = (417227179750000000 : Int) * 1 * (520209145785172471 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G015082E2AtanMagnitude) = N3.frac (417227179750000000) (520209145785172471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G015082E2AtanReduced = N3.frac (417227179750000000) (520209145785172471) := by simp only [q11EdgeS005G015082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (520209145785172471 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (520209145785172471 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (417227179750000000 : Int) * 520209145785172471 = (417227179750000000 : Int) * 520209145785172471 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G015082E2AtanMagnitude) = q11EdgeS005G015082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G015082E2AtanIndex_exact : atIdx q11EdgeS005G015082E2AtanReduced = q11EdgeS005G015082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G015082E2AtanReduced = N3.frac (417227179750000000) (520209145785172471) := by simp only [q11EdgeS005G015082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (520209145785172471 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 520209145785172471 ≤ (417227179750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (520209145785172471 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 520209145785172471 ≤ (417227179750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (520209145785172471 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 520209145785172471 ≤ (417227179750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G015082E2AtanIndex]
theorem q11EdgeS005G015082E2AtanRatio_exact : (q11EdgeS005G015082E2AtanReduced - (q11EdgeS005G015082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082E2AtanReduced * ((q11EdgeS005G015082E2AtanIndex : Rat) / 4)) = q11EdgeS005G015082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G015082E2AtanReduced = N3.frac (417227179750000000) (520209145785172471) := by simp only [q11EdgeS005G015082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G015082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G015082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G015082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (520209145785172471 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2080836583140689884 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((417227179750000000 : Int) * 4 - (3 : Int) * 520209145785172471) * (2080836583140689884 : Int) = (108281281644482587 : Int) * 520209145785172471 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082E2AtanReduced - ((q11EdgeS005G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (108281281644482587) (2080836583140689884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (520209145785172471 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (520209145785172471 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (417227179750000000 : Int) * (3 : Int) * (520209145785172471 : Int) = (312920384812500000 : Int) * 520209145785172471 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082E2AtanReduced * ((q11EdgeS005G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (312920384812500000) (520209145785172471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (520209145785172471 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (520209145785172471 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 520209145785172471 + (312920384812500000 : Int) * 1) * (520209145785172471 : Int) = (833129530597672471 : Int) * 1 * 520209145785172471 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082E2AtanReduced * ((q11EdgeS005G015082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (833129530597672471) (520209145785172471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2080836583140689884 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (520209145785172471 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3332518122390689884 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (833129530597672471 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (108281281644482587 : Int) * 520209145785172471 * (3332518122390689884 : Int) = (108281281644482587 : Int) * 2080836583140689884 * (833129530597672471 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082E2AtanReduced - ((q11EdgeS005G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082E2AtanReduced * ((q11EdgeS005G015082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (108281281644482587) (3332518122390689884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082E2AtanRatio = N3.frac (108281281644482587) (3332518122390689884) := by simp only [q11EdgeS005G015082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3332518122390689884 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3332518122390689884 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (108281281644482587 : Int) * 3332518122390689884 = (108281281644482587 : Int) * 3332518122390689884 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082E2AtanReduced - ((q11EdgeS005G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082E2AtanReduced * ((q11EdgeS005G015082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082E2AtanDown_exact : rdn q11EdgeS005G015082E2AtanRatio = q11EdgeS005G015082E2AtanDown := by
  have hBridge1 : q11EdgeS005G015082E2AtanRatio = N3.frac (108281281644482587) (3332518122390689884) := by simp only [q11EdgeS005G015082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3332518122390689884 : Nat) := by decide +kernel
  have hInt3 : (35725695664 : Int) * 3332518122390689884 ≤ (108281281644482587 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (108281281644482587 : Int) * 1099511627776 < ((35725695664 : Int)+1) * 3332518122390689884 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082E2AtanRatio) = N3.frac (35725695664) 1099511627776 := root129_rdn_cert (35725695664 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (35725695664 : Int) * 68719476736 = (2232855979 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082E2AtanRatio) = q11EdgeS005G015082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082E2AtanUp_exact : rup q11EdgeS005G015082E2AtanRatio = q11EdgeS005G015082E2AtanUp := by
  have hBridge1 : q11EdgeS005G015082E2AtanRatio = N3.frac (108281281644482587) (3332518122390689884) := by simp only [q11EdgeS005G015082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3332518122390689884 : Nat) := by decide +kernel
  have hInt3 : ((35725695665 : Int)-1) * 3332518122390689884 < (108281281644482587 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (108281281644482587 : Int) * 1099511627776 ≤ (35725695665 : Int) * 3332518122390689884 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082E2AtanRatio) = N3.frac (35725695665) 1099511627776 := root129_rup_cert (35725695665 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082E2AtanUp = N3.frac (35725695665) (1099511627776) := by simp only [q11EdgeS005G015082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (35725695665 : Int) * 1099511627776 = (35725695665 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082E2AtanRatio) = q11EdgeS005G015082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082E2AtanH0 : Rat := ((8134838065487767716711361712644961077407940170342333428285263435799326552853566239754464757026441512962737309373 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS005G015082E2AtanH1 : Rat := ((574044752715208684711689383635372741304809959526355590345690464334810333636281980912164187 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS005G015082E2AtanH2 : Rat := ((72926427388962203854719778488528978483275657425704128003807180967373 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS005G015082E2AtanH3 : Rat := ((2205962449026187249124434688579193731725590415 : Rat) / (693 * 2 ^ 144))
def q11EdgeS005G015082E2AtanH4 : Rat := ((51901160499159492914687 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G015082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082E2AtanP1 : Rat := ((4985645822956048441 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G015082E2AtanP2 : Rat := ((24856664271959093515916555625538530481 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G015082E2AtanP3 : Rat := ((123926524400113701468203557426762002684503192233791030121 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G015082E2AtanP4 : Rat := ((617853758728887692501181496441688471820855908850620188338479026328966091361 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G015082E2AtanP5 : Rat := ((3080400011404373077624479477878053956490338305317109087040864612395767044406645928529547618201 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G015082E2AtanP6 : Rat := ((15357783449891976615547300895252716721928432428487275073284525151350957291404325100410801296243538229038329274641 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G015082E2AtanH6_exact : hsum (-q11EdgeS005G015082E2AtanDown ^ 2) 6 0 = q11EdgeS005G015082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge8 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (-4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082E2AtanH5_exact : hsum (-q11EdgeS005G015082E2AtanDown ^ 2) 5 1 = q11EdgeS005G015082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge8 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (-4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4985645822956048441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH6)) = q11EdgeS005G015082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E2AtanDown ^ 2) 5 0 q11EdgeS005G015082E2AtanH6 q11EdgeS005G015082E2AtanH5 q11EdgeS005G015082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a8a7e12af6af04b7 : q11EdgeS005G015082E2AtanH4 = N3.frac (51901160499159492914687) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanH4_exact : hsum (-q11EdgeS005G015082E2AtanDown ^ 2) 4 2 = q11EdgeS005G015082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge8 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (-4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E2AtanH4 = N3.frac (51901160499159492914687) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a8a7e12af6af04b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4985645822956048441 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-4985645822956048441 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH5) = N3.frac (-4985645822956048441) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-4985645822956048441 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51901160499159492914687 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH5)) = N3.frac (51901160499159492914687) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51901160499159492914687 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51901160499159492914687 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH5)) = q11EdgeS005G015082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E2AtanDown ^ 2) 4 1 q11EdgeS005G015082E2AtanH5 q11EdgeS005G015082E2AtanH4 q11EdgeS005G015082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f7e19c8827c34b31 : q11EdgeS005G015082E2AtanH3 = N3.frac (2205962449026187249124434688579193731725590415) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanH3_exact : hsum (-q11EdgeS005G015082E2AtanDown ^ 2) 3 3 = q11EdgeS005G015082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge8 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (-4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E2AtanH3 = N3.frac (2205962449026187249124434688579193731725590415) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f7e19c8827c34b31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E2AtanH4 = N3.frac (51901160499159492914687) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a8a7e12af6af04b7
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4985645822956048441 : Int) * (51901160499159492914687 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-258760804049205983943060058999151052352967 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH4) = N3.frac (-258760804049205983943060058999151052352967) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-258760804049205983943060058999151052352967 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2205962449026187249124434688579193731725590415 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH4)) = N3.frac (2205962449026187249124434688579193731725590415) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2205962449026187249124434688579193731725590415 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2205962449026187249124434688579193731725590415 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH4)) = q11EdgeS005G015082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E2AtanDown ^ 2) 3 2 q11EdgeS005G015082E2AtanH4 q11EdgeS005G015082E2AtanH3 q11EdgeS005G015082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3fa78c44bcf88a21 : q11EdgeS005G015082E2AtanH2 = N3.frac (72926427388962203854719778488528978483275657425704128003807180967373) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanH2_exact : hsum (-q11EdgeS005G015082E2AtanDown ^ 2) 2 4 = q11EdgeS005G015082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge8 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (-4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E2AtanH2 = N3.frac (72926427388962203854719778488528978483275657425704128003807180967373) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_3fa78c44bcf88a21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E2AtanH3 = N3.frac (2205962449026187249124434688579193731725590415) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f7e19c8827c34b31
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4985645822956048441 : Int) * (2205962449026187249124434688579193731725590415 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-10998147469585305387482939250926222743728737375281219086065293015 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH3) = N3.frac (-10998147469585305387482939250926222743728737375281219086065293015) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-10998147469585305387482939250926222743728737375281219086065293015 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72926427388962203854719778488528978483275657425704128003807180967373 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH3)) = N3.frac (72926427388962203854719778488528978483275657425704128003807180967373) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72926427388962203854719778488528978483275657425704128003807180967373 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72926427388962203854719778488528978483275657425704128003807180967373 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH3)) = q11EdgeS005G015082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E2AtanDown ^ 2) 2 3 q11EdgeS005G015082E2AtanH3 q11EdgeS005G015082E2AtanH2 q11EdgeS005G015082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b92a6d3186d0e5ea : q11EdgeS005G015082E2AtanH1 = N3.frac (574044752715208684711689383635372741304809959526355590345690464334810333636281980912164187) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanH1_exact : hsum (-q11EdgeS005G015082E2AtanDown ^ 2) 1 5 = q11EdgeS005G015082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge8 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (-4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E2AtanH1 = N3.frac (574044752715208684711689383635372741304809959526355590345690464334810333636281980912164187) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b92a6d3186d0e5ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E2AtanH2 = N3.frac (72926427388962203854719778488528978483275657425704128003807180967373) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_3fa78c44bcf88a21
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4985645822956048441 : Int) * (72926427388962203854719778488528978483275657425704128003807180967373 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-363585338094886977777112974205329011216894644581023298045428976788885413194067828515493 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH2) = N3.frac (-363585338094886977777112974205329011216894644581023298045428976788885413194067828515493) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-363585338094886977777112974205329011216894644581023298045428976788885413194067828515493 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (574044752715208684711689383635372741304809959526355590345690464334810333636281980912164187 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH2)) = N3.frac (574044752715208684711689383635372741304809959526355590345690464334810333636281980912164187) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (574044752715208684711689383635372741304809959526355590345690464334810333636281980912164187 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (574044752715208684711689383635372741304809959526355590345690464334810333636281980912164187 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH2)) = q11EdgeS005G015082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E2AtanDown ^ 2) 1 4 q11EdgeS005G015082E2AtanH2 q11EdgeS005G015082E2AtanH1 q11EdgeS005G015082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_57f117f5888ee37c : q11EdgeS005G015082E2AtanH0 = N3.frac (8134838065487767716711361712644961077407940170342333428285263435799326552853566239754464757026441512962737309373) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanH0_exact : hsum (-q11EdgeS005G015082E2AtanDown ^ 2) 0 6 = q11EdgeS005G015082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge8 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (-4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E2AtanH0 = N3.frac (8134838065487767716711361712644961077407940170342333428285263435799326552853566239754464757026441512962737309373) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_57f117f5888ee37c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E2AtanH1 = N3.frac (574044752715208684711689383635372741304809959526355590345690464334810333636281980912164187) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b92a6d3186d0e5ea
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4985645822956048441 : Int) * (574044752715208684711689383635372741304809959526355590345690464334810333636281980912164187 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-2861983823564417925688555230091722448799861624994923715499780559777719168552016847252272376782043042917382467 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH1) = N3.frac (-2861983823564417925688555230091722448799861624994923715499780559777719168552016847252272376782043042917382467) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-2861983823564417925688555230091722448799861624994923715499780559777719168552016847252272376782043042917382467 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8134838065487767716711361712644961077407940170342333428285263435799326552853566239754464757026441512962737309373 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH1)) = N3.frac (8134838065487767716711361712644961077407940170342333428285263435799326552853566239754464757026441512962737309373) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8134838065487767716711361712644961077407940170342333428285263435799326552853566239754464757026441512962737309373 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8134838065487767716711361712644961077407940170342333428285263435799326552853566239754464757026441512962737309373 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082E2AtanDown ^ 2)) * q11EdgeS005G015082E2AtanH1)) = q11EdgeS005G015082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E2AtanDown ^ 2) 0 5 q11EdgeS005G015082E2AtanH1 q11EdgeS005G015082E2AtanH0 q11EdgeS005G015082E2AtanH1_exact hBridge33
theorem q11EdgeS005G015082E2AtanP0_exact : (q11EdgeS005G015082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G015082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_648b4224a21fa59e : q11EdgeS005G015082E2AtanP1 = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanP1_exact : (q11EdgeS005G015082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G015082E2AtanP1 = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_648b4224a21fa59e
  have hBridge2 : q11EdgeS005G015082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge10 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4985645822956048441 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E2AtanP0 * (q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4985645822956048441 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (4985645822956048441 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E2AtanP0 * (q11EdgeS005G015082E2AtanDown ^ 2)) = q11EdgeS005G015082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2AtanDown ^ 2) 0 q11EdgeS005G015082E2AtanP0 q11EdgeS005G015082E2AtanP1 q11EdgeS005G015082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_143964da5a5dc31f : q11EdgeS005G015082E2AtanP2 = N3.frac (24856664271959093515916555625538530481) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanP2_exact : (q11EdgeS005G015082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G015082E2AtanP2 = N3.frac (24856664271959093515916555625538530481) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_143964da5a5dc31f
  have hBridge2 : q11EdgeS005G015082E2AtanP1 = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_648b4224a21fa59e
  have hBridge3 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge10 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4985645822956048441 : Int) * (4985645822956048441 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (24856664271959093515916555625538530481 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E2AtanP1 * (q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (24856664271959093515916555625538530481) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24856664271959093515916555625538530481 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (24856664271959093515916555625538530481 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E2AtanP1 * (q11EdgeS005G015082E2AtanDown ^ 2)) = q11EdgeS005G015082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2AtanDown ^ 2) 1 q11EdgeS005G015082E2AtanP1 q11EdgeS005G015082E2AtanP2 q11EdgeS005G015082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fbb1d0de0786fc4f : q11EdgeS005G015082E2AtanP3 = N3.frac (123926524400113701468203557426762002684503192233791030121) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanP3_exact : (q11EdgeS005G015082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G015082E2AtanP3 = N3.frac (123926524400113701468203557426762002684503192233791030121) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fbb1d0de0786fc4f
  have hBridge2 : q11EdgeS005G015082E2AtanP2 = N3.frac (24856664271959093515916555625538530481) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_143964da5a5dc31f
  have hBridge3 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge10 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24856664271959093515916555625538530481 : Int) * (4985645822956048441 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (123926524400113701468203557426762002684503192233791030121 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E2AtanP2 * (q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (123926524400113701468203557426762002684503192233791030121) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123926524400113701468203557426762002684503192233791030121 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (123926524400113701468203557426762002684503192233791030121 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E2AtanP2 * (q11EdgeS005G015082E2AtanDown ^ 2)) = q11EdgeS005G015082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2AtanDown ^ 2) 2 q11EdgeS005G015082E2AtanP2 q11EdgeS005G015082E2AtanP3 q11EdgeS005G015082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac4bfc6624720216 : q11EdgeS005G015082E2AtanP4 = N3.frac (617853758728887692501181496441688471820855908850620188338479026328966091361) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanP4_exact : (q11EdgeS005G015082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G015082E2AtanP4 = N3.frac (617853758728887692501181496441688471820855908850620188338479026328966091361) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ac4bfc6624720216
  have hBridge2 : q11EdgeS005G015082E2AtanP3 = N3.frac (123926524400113701468203557426762002684503192233791030121) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fbb1d0de0786fc4f
  have hBridge3 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge10 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123926524400113701468203557426762002684503192233791030121 : Int) * (4985645822956048441 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (617853758728887692501181496441688471820855908850620188338479026328966091361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E2AtanP3 * (q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (617853758728887692501181496441688471820855908850620188338479026328966091361) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (617853758728887692501181496441688471820855908850620188338479026328966091361 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (617853758728887692501181496441688471820855908850620188338479026328966091361 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E2AtanP3 * (q11EdgeS005G015082E2AtanDown ^ 2)) = q11EdgeS005G015082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2AtanDown ^ 2) 3 q11EdgeS005G015082E2AtanP3 q11EdgeS005G015082E2AtanP4 q11EdgeS005G015082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d9e783f6b7671b8 : q11EdgeS005G015082E2AtanP5 = N3.frac (3080400011404373077624479477878053956490338305317109087040864612395767044406645928529547618201) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanP5_exact : (q11EdgeS005G015082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G015082E2AtanP5 = N3.frac (3080400011404373077624479477878053956490338305317109087040864612395767044406645928529547618201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3d9e783f6b7671b8
  have hBridge2 : q11EdgeS005G015082E2AtanP4 = N3.frac (617853758728887692501181496441688471820855908850620188338479026328966091361) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ac4bfc6624720216
  have hBridge3 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge10 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (617853758728887692501181496441688471820855908850620188338479026328966091361 : Int) * (4985645822956048441 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (3080400011404373077624479477878053956490338305317109087040864612395767044406645928529547618201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E2AtanP4 * (q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (3080400011404373077624479477878053956490338305317109087040864612395767044406645928529547618201) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3080400011404373077624479477878053956490338305317109087040864612395767044406645928529547618201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (3080400011404373077624479477878053956490338305317109087040864612395767044406645928529547618201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E2AtanP4 * (q11EdgeS005G015082E2AtanDown ^ 2)) = q11EdgeS005G015082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2AtanDown ^ 2) 4 q11EdgeS005G015082E2AtanP4 q11EdgeS005G015082E2AtanP5 q11EdgeS005G015082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5744d1c37c77750d : q11EdgeS005G015082E2AtanP6 = N3.frac (15357783449891976615547300895252716721928432428487275073284525151350957291404325100410801296243538229038329274641) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanP6_exact : (q11EdgeS005G015082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G015082E2AtanP6 = N3.frac (15357783449891976615547300895252716721928432428487275073284525151350957291404325100410801296243538229038329274641) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_5744d1c37c77750d
  have hBridge2 : q11EdgeS005G015082E2AtanP5 = N3.frac (3080400011404373077624479477878053956490338305317109087040864612395767044406645928529547618201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3d9e783f6b7671b8
  have hBridge3 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2232855979 : Int) * (2232855979 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4985645822956048441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E2AtanDown ^ 2) = (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanDown) := pow_two q11EdgeS005G015082E2AtanDown
  have hBridge10 : (q11EdgeS005G015082E2AtanDown ^ 2) = N3.frac (4985645822956048441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3080400011404373077624479477878053956490338305317109087040864612395767044406645928529547618201 : Int) * (4985645822956048441 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (15357783449891976615547300895252716721928432428487275073284525151350957291404325100410801296243538229038329274641 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E2AtanP5 * (q11EdgeS005G015082E2AtanDown ^ 2)) = N3.frac (15357783449891976615547300895252716721928432428487275073284525151350957291404325100410801296243538229038329274641) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15357783449891976615547300895252716721928432428487275073284525151350957291404325100410801296243538229038329274641 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (15357783449891976615547300895252716721928432428487275073284525151350957291404325100410801296243538229038329274641 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E2AtanP5 * (q11EdgeS005G015082E2AtanDown ^ 2)) = q11EdgeS005G015082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E2AtanDown ^ 2) 5 q11EdgeS005G015082E2AtanP5 q11EdgeS005G015082E2AtanP6 q11EdgeS005G015082E2AtanP5_exact hBridge19
def q11EdgeS005G015082E2AtanSeries : QI := ⟨((1115097042356170048967940131447842874865838657254340903875236147048444083706129043678457308446027173725508916752075720021212515093232332592514381 : Rat) / (45045 * 2 ^ 468)), ((1115097042387393775798499767685200621545780076477314653942771744108836590247836482886906573857802628272149547477278425399177124307987895032085171 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS005G015082E2AtanShifted : QI := ⟨((2213195550313593848357231525649266782020726030579680924807380202265404951931989709936573780853315119511611338026351220545860506804209328356313618052948197597629 : Rat) / (4295825958251953125 * 2 ^ 468)), ((2213195550316571574994584515483934924752577558520938935646470684804336753201874964872962778705692913360623202815715271551408313505273497415839965838774819659331 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS005G015082E2AtanPositive : QI := ⟨((2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629 : Rat) / (4295825958251953125 * 2 ^ 468)), ((2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS005G015082E2AtanValue : QI := ⟨((-983858743439 : Rat) / 1099511627776), ((-983858743437 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0903c66c425e4694 : q11EdgeS005G015082E2AtanSeries.lo = N3.frac (1115097042356170048967940131447842874865838657254340903875236147048444083706129043678457308446027173725508916752075720021212515093232332592514381) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a284368a2b5214e : q11EdgeS005G015082E2AtanSeries.hi = N3.frac (1115097042387393775798499767685200621545780076477314653942771744108836590247836482886906573857802628272149547477278425399177124307987895032085171) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanSeries_exact : atser q11EdgeS005G015082E2AtanRatio = q11EdgeS005G015082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082E2AtanRatio q11EdgeS005G015082E2AtanDown q11EdgeS005G015082E2AtanUp q11EdgeS005G015082E2AtanH0 q11EdgeS005G015082E2AtanP6 q11EdgeS005G015082E2AtanSeries
    q11EdgeS005G015082E2AtanDown_exact q11EdgeS005G015082E2AtanUp_exact q11EdgeS005G015082E2AtanH0_exact q11EdgeS005G015082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E2AtanDown = N3.frac (2232855979) (68719476736) := by simp only [q11EdgeS005G015082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082E2AtanUp = N3.frac (35725695665) (1099511627776) := by simp only [q11EdgeS005G015082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082E2AtanH0 = N3.frac (8134838065487767716711361712644961077407940170342333428285263435799326552853566239754464757026441512962737309373) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_57f117f5888ee37c
  have hBridge7 : q11EdgeS005G015082E2AtanP6 = N3.frac (15357783449891976615547300895252716721928432428487275073284525151350957291404325100410801296243538229038329274641) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_5744d1c37c77750d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 68719476736 ≤ (2232855979 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G015082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2232855979 : Int) * (8134838065487767716711361712644961077407940170342333428285263435799326552853566239754464757026441512962737309373 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (18163921812721155697622142217310981245912601031423157672158318180214608937712544889908304124671272193312654005439875791167 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanH0) = N3.frac (18163921812721155697622142217310981245912601031423157672158318180214608937712544889908304124671272193312654005439875791167) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2232855979 : Int) * (15357783449891976615547300895252716721928432428487275073284525151350957291404325100410801296243538229038329274641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (34291718600278546890152975161277081248551180758045302072801015152369864915485792606912033030498334574823304941052889928539 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanP6) = N3.frac (34291718600278546890152975161277081248551180758045302072801015152369864915485792606912033030498334574823304941052889928539) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34291718600278546890152975161277081248551180758045302072801015152369864915485792606912033030498334574823304941052889928539 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (34291718600278546890152975161277081248551180758045302072801015152369864915485792606912033030498334574823304941052889928539 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanP6) / (13 : Rat)) = N3.frac (34291718600278546890152975161277081248551180758045302072801015152369864915485792606912033030498334574823304941052889928539) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((18163921812721155697622142217310981245912601031423157672158318180214608937712544889908304124671272193312654005439875791167 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (34291718600278546890152975161277081248551180758045302072801015152369864915485792606912033030498334574823304941052889928539 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1115097042356170048967940131447842874865838657254340903875236147048444083706129043678457308446027173725508916752075720021212515093232332592514381 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanH0) - ((q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanP6) / (13 : Rat))) = N3.frac (1115097042356170048967940131447842874865838657254340903875236147048444083706129043678457308446027173725508916752075720021212515093232332592514381) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((18163921812721155697622142217310981245912601031423157672158318180214608937712544889908304124671272193312654005439875791167 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (34291718600278546890152975161277081248551180758045302072801015152369864915485792606912033030498334574823304941052889928539 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1115097042356170049205581741347773204814598775121991076927695829701698027070640078684380472310343716491409305653429178624738018334728859797289651 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanH0) + ((q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanP6) / (13 : Rat))) = N3.frac (1115097042356170049205581741347773204814598775121991076927695829701698027070640078684380472310343716491409305653429178624738018334728859797289651) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((35725695665 : Int) * 68719476736 - (2232855979 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge43 : (q11EdgeS005G015082E2AtanUp - q11EdgeS005G015082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1115097042356170049205581741347773204814598775121991076927695829701698027070640078684380472310343716491409305653429178624738018334728859797289651 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1115097042387393775798499767685200621545780076477314653942771744108836590247836482886906573857802628272149547477278425399177124307987895032085171 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanH0) + ((q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G015082E2AtanUp - q11EdgeS005G015082E2AtanDown)) = N3.frac (1115097042387393775798499767685200621545780076477314653942771744108836590247836482886906573857802628272149547477278425399177124307987895032085171) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G015082E2AtanSeries.lo = N3.frac (1115097042356170048967940131447842874865838657254340903875236147048444083706129043678457308446027173725508916752075720021212515093232332592514381) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0903c66c425e4694
  have hBridge52 : q11EdgeS005G015082E2AtanSeries.hi = N3.frac (1115097042387393775798499767685200621545780076477314653942771744108836590247836482886906573857802628272149547477278425399177124307987895032085171) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a284368a2b5214e
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1115097042356170048967940131447842874865838657254340903875236147048444083706129043678457308446027173725508916752075720021212515093232332592514381 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1115097042356170048967940131447842874865838657254340903875236147048444083706129043678457308446027173725508916752075720021212515093232332592514381 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanH0) - ((q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanP6) / (13 : Rat))) = q11EdgeS005G015082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1115097042387393775798499767685200621545780076477314653942771744108836590247836482886906573857802628272149547477278425399177124307987895032085171 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1115097042387393775798499767685200621545780076477314653942771744108836590247836482886906573857802628272149547477278425399177124307987895032085171 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanH0) + ((q11EdgeS005G015082E2AtanDown * q11EdgeS005G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G015082E2AtanUp - q11EdgeS005G015082E2AtanDown)) = q11EdgeS005G015082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7401924bc418deea : q11EdgeS005G015082E2AtanShifted.lo = N3.frac (2213195550313593848357231525649266782020726030579680924807380202265404951931989709936573780853315119511611338026351220545860506804209328356313618052948197597629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c27d3ca50280b76 : q11EdgeS005G015082E2AtanShifted.hi = N3.frac (2213195550316571574994584515483934924752577558520938935646470684804336753201874964872962778705692913360623202815715271551408313505273497415839965838774819659331) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanShifted_exact : atanS q11EdgeS005G015082E2AtanReduced = q11EdgeS005G015082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082E2AtanReduced q11EdgeS005G015082E2AtanRatio q11EdgeS005G015082E2AtanIndex q11EdgeS005G015082E2AtanSeries q11EdgeS005G015082E2AtanShifted
    q11EdgeS005G015082E2AtanIndex_exact q11EdgeS005G015082E2AtanRatio_exact q11EdgeS005G015082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082E2AtanSeries.lo = N3.frac (1115097042356170048967940131447842874865838657254340903875236147048444083706129043678457308446027173725508916752075720021212515093232332592514381) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0903c66c425e4694
  have hBridge9 : q11EdgeS005G015082E2AtanSeries.hi = N3.frac (1115097042387393775798499767685200621545780076477314653942771744108836590247836482886906573857802628272149547477278425399177124307987895032085171) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a284368a2b5214e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1115097042356170048967940131447842874865838657254340903875236147048444083706129043678457308446027173725508916752075720021212515093232332592514381 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (2213195550313593848357231525649266782020726030579680924807380202265404951931989709936573780853315119511611338026351220545860506804209328356313618052948197597629 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G015082E2AtanSeries.lo) = N3.frac (2213195550313593848357231525649266782020726030579680924807380202265404951931989709936573780853315119511611338026351220545860506804209328356313618052948197597629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1115097042387393775798499767685200621545780076477314653942771744108836590247836482886906573857802628272149547477278425399177124307987895032085171 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (2213195550316571574994584515483934924752577558520938935646470684804336753201874964872962778705692913360623202815715271551408313505273497415839965838774819659331 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G015082E2AtanSeries.hi) = N3.frac (2213195550316571574994584515483934924752577558520938935646470684804336753201874964872962778705692913360623202815715271551408313505273497415839965838774819659331) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082E2AtanShifted.lo = N3.frac (2213195550313593848357231525649266782020726030579680924807380202265404951931989709936573780853315119511611338026351220545860506804209328356313618052948197597629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7401924bc418deea
  have hBridge21 : q11EdgeS005G015082E2AtanShifted.hi = N3.frac (2213195550316571574994584515483934924752577558520938935646470684804336753201874964872962778705692913360623202815715271551408313505273497415839965838774819659331) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8c27d3ca50280b76
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2213195550313593848357231525649266782020726030579680924807380202265404951931989709936573780853315119511611338026351220545860506804209328356313618052948197597629 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (2213195550313593848357231525649266782020726030579680924807380202265404951931989709936573780853315119511611338026351220545860506804209328356313618052948197597629 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G015082E2AtanSeries.lo) = q11EdgeS005G015082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2213195550316571574994584515483934924752577558520938935646470684804336753201874964872962778705692913360623202815715271551408313505273497415839965838774819659331 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (2213195550316571574994584515483934924752577558520938935646470684804336753201874964872962778705692913360623202815715271551408313505273497415839965838774819659331 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G015082E2AtanSeries.hi) = q11EdgeS005G015082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8d88ee8c9558c286 : q11EdgeS005G015082E2AtanPositive.lo = N3.frac (2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d2f49716a35245e : q11EdgeS005G015082E2AtanPositive.hi = N3.frac (2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E2AtanPositive_exact : atanP q11EdgeS005G015082E2AtanMagnitude = q11EdgeS005G015082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082E2AtanMagnitude q11EdgeS005G015082E2AtanReduced q11EdgeS005G015082E2AtanShifted q11EdgeS005G015082E2AtanPositive
    q11EdgeS005G015082E2AtanReduced_exact q11EdgeS005G015082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E2AtanMagnitude = N3.frac (520209145785172471) (417227179750000000) := by simp only [q11EdgeS005G015082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 417227179750000000 < (520209145785172471 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G015082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G015082E2AtanShifted.lo = N3.frac (2213195550313593848357231525649266782020726030579680924807380202265404951931989709936573780853315119511611338026351220545860506804209328356313618052948197597629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7401924bc418deea
  have hBridge24 : q11EdgeS005G015082E2AtanShifted.hi = N3.frac (2213195550316571574994584515483934924752577558520938935646470684804336753201874964872962778705692913360623202815715271551408313505273497415839965838774819659331) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8c27d3ca50280b76
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (2213195550316571574994584515483934924752577558520938935646470684804336753201874964872962778705692913360623202815715271551408313505273497415839965838774819659331 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082E2AtanShifted.hi) = N3.frac (2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (2213195550313593848357231525649266782020726030579680924807380202265404951931989709936573780853315119511611338026351220545860506804209328356313618052948197597629 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082E2AtanShifted.lo) = N3.frac (2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G015082E2AtanPositive.lo = N3.frac (2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8d88ee8c9558c286
  have hBridge46 : q11EdgeS005G015082E2AtanPositive.hi = N3.frac (2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7d2f49716a35245e
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082E2AtanShifted.hi) = q11EdgeS005G015082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082E2AtanShifted.lo) = q11EdgeS005G015082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G015082E2AtanValue_exact : atanI q11EdgeS005G015082E2AtanArgument = q11EdgeS005G015082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082E2AtanArgument q11EdgeS005G015082E2AtanMagnitude q11EdgeS005G015082E2AtanPositive q11EdgeS005G015082E2AtanValue
    q11EdgeS005G015082E2AtanMagnitude_exact q11EdgeS005G015082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E2AtanArgument = N3.frac (-520209145785172471) (417227179750000000) := by simp only [q11EdgeS005G015082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-520209145785172471 : Int) * 1 < (0 : Int) * 417227179750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082E2AtanPositive.lo = N3.frac (2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8d88ee8c9558c286
  have hBridge10 : q11EdgeS005G015082E2AtanPositive.hi = N3.frac (2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7d2f49716a35245e
  have hBridge11 : (-q11EdgeS005G015082E2AtanPositive.hi) = N3.frac (-2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-983858743439 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (-2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2566688913330413600152167989327705166281236562226530218234962397445020574288917600303210090389623907692936459054189437332170750458293778111860174956260841488384 rfl
  have hInt14 : (-2929662362209962865421749764688130667997306061516157003416260730658820998542613849821539770623197958141948270333996938380431301709043232409004796626337465409091 : Int) * 1099511627776 < ((-983858743439 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 707356120259147638327261103303811258714740946989493984303010204764169099017883345319617497550524073375518319521236561169435862577800939840139825043739158511615 rfl
  have hBridge15 : (rdn (-q11EdgeS005G015082E2AtanPositive.hi)) = N3.frac (-983858743439) 1099511627776 := root129_rdn_cert (-983858743439 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G015082E2AtanPositive.lo) = N3.frac (-2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-983858743437 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (-2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2566688959848045980159024996575723753982847218931771310479183964516804276361506375703110591357127867114728241080605717686790741516526873966996043621375615696895 rfl
  have hInt19 : (-2929662362206985138768026549685514719073057388111741410452190360573809076260038731874104824404286159564822267604932147469541221115101933356970415775330369757629 : Int) * 1099511627776 ≤ (-983858743437 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 707356073741515258320404096055792671013130290284252892058788637692385396945294569919716996583020113953726537494820280814815871519567843985003956378624384303104 rfl
  have hBridge20 : (rup (-q11EdgeS005G015082E2AtanPositive.lo)) = N3.frac (-983858743437) 1099511627776 := root129_rup_cert (-983858743437 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G015082E2AtanValue.lo = N3.frac (-983858743439) (1099511627776) := by simp only [q11EdgeS005G015082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G015082E2AtanValue.hi = N3.frac (-983858743437) (1099511627776) := by simp only [q11EdgeS005G015082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-983858743439 : Int) * 1099511627776 = (-983858743439 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G015082E2AtanPositive.hi)) = q11EdgeS005G015082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-983858743437 : Int) * 1099511627776 = (-983858743437 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G015082E2AtanPositive.lo)) = q11EdgeS005G015082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G015082E2 : EV := ⟨⟨((-370025626675 : Rat) / 1099511627776), ((-185012813283 : Rat) / 549755813888)⟩, ⟨((294113393673 : Rat) / 549755813888), ((294113393713 : Rat) / 549755813888)⟩, ⟨((-983858743439 : Rat) / 1099511627776), ((-983858743437 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G015082E2AtU_exact : edge q11EdgeS005G015082E2U q11EdgeS005G015082Y = q11EdgeS005G015082E2 := by
  refine q11Edge082_exact q11EdgeS005G015082E2U q11EdgeS005G015082Y q11EdgeS005G015082E2LogArgument q11EdgeS005G015082E2AtanArgument q11EdgeS005G015082E2LogValue q11EdgeS005G015082E2AtanValue q11EdgeS005G015082E2
    q11EdgeS005G015082E2LogArgument_exact q11EdgeS005G015082E2AtanArgument_exact q11EdgeS005G015082E2LogValue_exact q11EdgeS005G015082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E2U = N3.frac (-520209145785172471) (390560945858605000) := by simp only [q11EdgeS005G015082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-520209145785172471 : Int) * 1 < (0 : Int) * 390560945858605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G015082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082E2LogValue.lo = N3.frac (294113393673) (274877906944) := by simp only [q11EdgeS005G015082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082E2LogValue.hi = N3.frac (294113393713) (274877906944) := by simp only [q11EdgeS005G015082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (294113393673 : Int) * (549755813888 : Int) = (294113393673 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.lo) = N3.frac (294113393673) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (294113393713 : Int) * (549755813888 : Int) = (294113393713 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.hi) = N3.frac (294113393713) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082E2AtanValue.lo = N3.frac (-983858743439) (1099511627776) := by simp only [q11EdgeS005G015082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082E2AtanValue.hi = N3.frac (-983858743437) (1099511627776) := by simp only [q11EdgeS005G015082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((294113393713 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-255642420175 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.hi) - (1 : Rat)) = N3.frac (-255642420175) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-520209145785172471 : Int) * (-255642420175 : Int) * (8588526026534579789732249600 : Int) = (5319501001027635644649000097 : Int) * 390560945858605000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.hi) - (1 : Rat))) = N3.frac (5319501001027635644649000097) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (-983858743439 : Int) * (5367828766584112368582656 : Int) = (-5131157609967909827003125 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082E2AtanValue.lo) = N3.frac (-5131157609967909827003125) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5319501001027635644649000097 : Int) * 5367828766584112368582656 + (-5131157609967909827003125 : Int) * 8588526026534579789732249600) * (8588526026534579789732249600 : Int) = (-2890351174921020078555999903 : Int) * 8588526026534579789732249600 * 5367828766584112368582656 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E2AtanValue.lo)) = N3.frac (-2890351174921020078555999903) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((294113393673 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-255642420215 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.lo) - (1 : Rat)) = N3.frac (-255642420215) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (42942630132672898948661248000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-520209145785172471 : Int) * (-255642420215 : Int) * (42942630132672898948661248000 : Int) = (26597505009299851389526380253 : Int) * 390560945858605000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.lo) - (1 : Rat))) = N3.frac (26597505009299851389526380253) (42942630132672898948661248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (-983858743437 : Int) * (5367828766584112368582656 : Int) = (-5131157609957479147509375 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082E2AtanValue.hi) = N3.frac (-5131157609957479147509375) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42942630132672898948661248000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (42942630132672898948661248000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((26597505009299851389526380253 : Int) * 5367828766584112368582656 + (-5131157609957479147509375 : Int) * 42942630132672898948661248000) * (42942630132672898948661248000 : Int) = (-14451755870359981790548619747 : Int) * 42942630132672898948661248000 * 5367828766584112368582656 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E2AtanValue.hi)) = N3.frac (-14451755870359981790548619747) (42942630132672898948661248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8588526026534579789732249600 : Nat) := by decide +kernel
  have hInt79 : (-370025626675 : Int) * 8588526026534579789732249600 ≤ (-2890351174921020078555999903 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2890351174921020078555999903 : Int) * 1099511627776 < ((-370025626675 : Int)+1) * 8588526026534579789732249600 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E2AtanValue.lo))) = N3.frac (-370025626675) 1099511627776 := root129_rdn_cert (-370025626675 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42942630132672898948661248000 : Nat) := by decide +kernel
  have hInt83 : ((-370025626566 : Int)-1) * 42942630132672898948661248000 < (-14451755870359981790548619747 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-14451755870359981790548619747 : Int) * 1099511627776 ≤ (-370025626566 : Int) * 42942630132672898948661248000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E2AtanValue.hi))) = N3.frac (-370025626566) 1099511627776 := root129_rup_cert (-370025626566 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082E2.g.lo = N3.frac (-370025626675) (1099511627776) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-370025626675 : Int) * 1099511627776 = (-370025626675 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E2AtanValue.lo))) = q11EdgeS005G015082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082E2.g.hi = N3.frac (-185012813283) (549755813888) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-370025626566 : Int) * 549755813888 = (-185012813283 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E2AtanValue.hi))) = q11EdgeS005G015082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082E2.l.lo = N3.frac (294113393673) (549755813888) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (294113393673 : Int) * 549755813888 = (294113393673 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.lo) = q11EdgeS005G015082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082E2.l.hi = N3.frac (294113393713) (549755813888) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (294113393713 : Int) * 549755813888 = (294113393713 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E2LogValue.hi) = q11EdgeS005G015082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082E2.a.lo = N3.frac (-983858743439) (1099511627776) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-983858743439 : Int) * 1099511627776 = (-983858743439 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082E2AtanValue.lo = q11EdgeS005G015082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082E2.a.hi = N3.frac (-983858743437) (1099511627776) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-983858743437 : Int) * 1099511627776 = (-983858743437 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082E2AtanValue.hi = q11EdgeS005G015082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082E2_exact : edge (q11EdgeS005G015082X - 2) q11EdgeS005G015082Y = q11EdgeS005G015082E2 := by
  rw [q11EdgeS005G015082E2U_exact]
  exact q11EdgeS005G015082E2AtU_exact

end Li2Lean.P0.Q11Data
end
