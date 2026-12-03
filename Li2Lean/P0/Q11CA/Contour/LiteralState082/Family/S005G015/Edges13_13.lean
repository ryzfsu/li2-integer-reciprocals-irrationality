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

def q11EdgeS005G015082F04U : Rat := ((2018437002295760029 : Rat) / 390560945858605000)
def q11EdgeS005G015082F04LogArgument : Rat := ((4248166451758832786642360110754080841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082F04AtanArgument : Rat := ((2018437002295760029 : Rat) / 417227179750000000)
theorem q11EdgeS005G015082F04U_exact : q11EdgeS005G015082X + frequencyEdge 4 = q11EdgeS005G015082F04U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 2 + (9 : Int) * 390560945858605000) * (390560945858605000 : Int) = (2018437002295760029 : Int) * 390560945858605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X + frequencyEdge 4) = N3.frac (2018437002295760029) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082F04U = N3.frac (2018437002295760029) (390560945858605000) := by simp only [q11EdgeS005G015082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2018437002295760029 : Int) * 390560945858605000 = (2018437002295760029 : Int) * 390560945858605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X + frequencyEdge 4) = q11EdgeS005G015082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082F04LogArgument_exact : q11EdgeS005G015082F04U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082F04LogArgument := by
  have hBridge1 : q11EdgeS005G015082F04U = N3.frac (2018437002295760029) (390560945858605000) := by simp only [q11EdgeS005G015082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2018437002295760029 : Int) * (2018437002295760029 : Int) * (152537852429968186100652546025000000 : Int) = (4074087932236693976579860110754080841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F04U * q11EdgeS005G015082F04U) = N3.frac (4074087932236693976579860110754080841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04U ^ 2) = (q11EdgeS005G015082F04U * q11EdgeS005G015082F04U) := pow_two q11EdgeS005G015082F04U
  have hBridge8 : (q11EdgeS005G015082F04U ^ 2) = N3.frac (4074087932236693976579860110754080841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4074087932236693976579860110754080841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (4248166451758832786642360110754080841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082F04U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (4248166451758832786642360110754080841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082F04LogArgument = N3.frac (4248166451758832786642360110754080841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4248166451758832786642360110754080841 : Int) * 152537852429968186100652546025000000 = (4248166451758832786642360110754080841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082F04U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082F04AtanArgument_exact : q11EdgeS005G015082F04U / q11EdgeS005G015082Y = q11EdgeS005G015082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G015082F04U = N3.frac (2018437002295760029) (390560945858605000) := by simp only [q11EdgeS005G015082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2018437002295760029 : Int) * 78112189171721 * (417227179750000000 : Int) = (2018437002295760029 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F04U / q11EdgeS005G015082Y) = N3.frac (2018437002295760029) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082F04AtanArgument = N3.frac (2018437002295760029) (417227179750000000) := by simp only [q11EdgeS005G015082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2018437002295760029 : Int) * 417227179750000000 = (2018437002295760029 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082F04U / q11EdgeS005G015082Y) = q11EdgeS005G015082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082F04LogK : Int := 5
def q11EdgeS005G015082F04LogDown : Rat := ((956915844171 : Rat) / 1099511627776)
def q11EdgeS005G015082F04LogUp : Rat := ((239228961043 : Rat) / 274877906944)
def q11EdgeS005G015082F04LogY : Rat := ((-142595783605 : Rat) / 2056427471947)
theorem q11EdgeS005G015082F04LogK_exact : logRed q11EdgeS005G015082F04LogArgument = q11EdgeS005G015082F04LogK := by
  have hBridge1 : q11EdgeS005G015082F04LogArgument = N3.frac (4248166451758832786642360110754080841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (26462465936947799179131160824280761 : Int) * 4248166451758832786642360110754080841 + (-736977466466983186085311600582849019 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082F04LogArgument.num = (4248166451758832786642360110754080841 : Int) ∧ q11EdgeS005G015082F04LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (26462465936947799179131160824280761) (-736977466466983186085311600582849019) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 4248166451758832786642360110754080841 := by decide +kernel
  have hInt6 : (4248166451758832786642360110754080841 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4248166451758832786642360110754080841 = 121 := N3.log2 hInt5 hInt6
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
  have hInt21 : (4248166451758832786642360110754080841 : Int) * 1 * (4881211277758981955220881472800000000 : Int) = (4248166451758832786642360110754080841 : Int) * 152537852429968186100652546025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F04LogArgument / pow2z (5 : Int)) = N3.frac (4248166451758832786642360110754080841) (4881211277758981955220881472800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4248166451758832786642360110754080841 : Int) * 3 ≤ (4 : Int) * 4881211277758981955220881472800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4881211277758981955220881472800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4881211277758981955220881472800000000 ≤ (4248166451758832786642360110754080841 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G015082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (121 : Int) - 116 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4248166451758832786642360110754080841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G015082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G015082F04LogDown_exact : rdn (q11EdgeS005G015082F04LogArgument / pow2z q11EdgeS005G015082F04LogK) = q11EdgeS005G015082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G015082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F04LogArgument = N3.frac (4248166451758832786642360110754080841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4881211277758981955220881472800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4248166451758832786642360110754080841 : Int) * 1 * (4881211277758981955220881472800000000 : Int) = (4248166451758832786642360110754080841 : Int) * 152537852429968186100652546025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F04LogArgument / pow2z q11EdgeS005G015082F04LogK) = N3.frac (4248166451758832786642360110754080841) (4881211277758981955220881472800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4881211277758981955220881472800000000 : Nat) := by decide +kernel
  have hInt17 : (956915844171 : Int) * 4881211277758981955220881472800000000 ≤ (4248166451758832786642360110754080841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4248166451758832786642360110754080841 : Int) * 1099511627776 < ((956915844171 : Int)+1) * 4881211277758981955220881472800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082F04LogArgument / pow2z q11EdgeS005G015082F04LogK)) = N3.frac (956915844171) 1099511627776 := root129_rdn_cert (956915844171 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082F04LogDown = N3.frac (956915844171) (1099511627776) := by simp only [q11EdgeS005G015082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (956915844171 : Int) * 1099511627776 = (956915844171 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082F04LogArgument / pow2z q11EdgeS005G015082F04LogK)) = q11EdgeS005G015082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082F04LogUp_exact : rup (q11EdgeS005G015082F04LogArgument / pow2z q11EdgeS005G015082F04LogK) = q11EdgeS005G015082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G015082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F04LogArgument = N3.frac (4248166451758832786642360110754080841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4881211277758981955220881472800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4248166451758832786642360110754080841 : Int) * 1 * (4881211277758981955220881472800000000 : Int) = (4248166451758832786642360110754080841 : Int) * 152537852429968186100652546025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F04LogArgument / pow2z q11EdgeS005G015082F04LogK) = N3.frac (4248166451758832786642360110754080841) (4881211277758981955220881472800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4881211277758981955220881472800000000 : Nat) := by decide +kernel
  have hInt17 : ((956915844172 : Int)-1) * 4881211277758981955220881472800000000 < (4248166451758832786642360110754080841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4248166451758832786642360110754080841 : Int) * 1099511627776 ≤ (956915844172 : Int) * 4881211277758981955220881472800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082F04LogArgument / pow2z q11EdgeS005G015082F04LogK)) = N3.frac (956915844172) 1099511627776 := root129_rup_cert (956915844172 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082F04LogUp = N3.frac (239228961043) (274877906944) := by simp only [q11EdgeS005G015082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (956915844172 : Int) * 274877906944 = (239228961043 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082F04LogArgument / pow2z q11EdgeS005G015082F04LogK)) = q11EdgeS005G015082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082F04LogY_exact : logCoordinate q11EdgeS005G015082F04LogDown = q11EdgeS005G015082F04LogY := by
  have hBridge1 : q11EdgeS005G015082F04LogDown = N3.frac (956915844171) (1099511627776) := by simp only [q11EdgeS005G015082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((956915844171 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-142595783605 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082F04LogDown - (1 : Rat)) = N3.frac (-142595783605) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((956915844171 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2056427471947 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082F04LogDown + (1 : Rat)) = N3.frac (2056427471947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-142595783605 : Int) * 1099511627776 * (2056427471947 : Int) = (-142595783605 : Int) * 1099511627776 * (2056427471947 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082F04LogDown - (1 : Rat)) / (q11EdgeS005G015082F04LogDown + (1 : Rat))) = N3.frac (-142595783605) (2056427471947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082F04LogDown = ((q11EdgeS005G015082F04LogDown - (1 : Rat)) / (q11EdgeS005G015082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082F04LogDown = N3.frac (-142595783605) (2056427471947) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-142595783605 : Int) * 2056427471947 = (-142595783605 : Int) * 2056427471947 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082F04LogDown = q11EdgeS005G015082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082F04LogH0 : Rat := ((85343812289178975055093630779466346905046752554672378211690798393143964454199917529743833997493032026456803477194427298246612 : Rat) / 85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087)
def q11EdgeS005G015082F04LogH1 : Rat := ((6735686883192458791759380921097939846670223971479383684053896542108686402314280916229384153670638741 : Rat) / 20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743)
def q11EdgeS005G015082F04LogH2 : Rat := ((4780964556253863341382476492880262625245836580146569935815258889852489086752 : Rat) / 23822697482679697012100376337003659138490150459916537789252556953076988315635)
def q11EdgeS005G015082F04LogH3 : Rat := ((161556183332599611697664280441915355916335340528029 : Rat) / 1126663273144903361938638993869721300624292531212303)
def q11EdgeS005G015082F04LogH4 : Rat := ((4245530494425358188440284 : Rat) / 38060045526404965247737281)
def q11EdgeS005G015082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082F04LogP1 : Rat := ((20333557501923986796025 : Rat) / 4228893947378329471970809)
def q11EdgeS005G015082F04LogP2 : Rat := ((413453560684049242296131943066278544955800625 : Rat) / 17883544018173069237121253870947957152766548114481)
def q11EdgeS005G015082F04LogP3 : Rat := ((8406981750544333792585462700933564916265853938903147269732442515625 : Rat) / 75627611056126022260636115355567171868222699872750913616674783978022185129)
def q11EdgeS005G015082F04LogP4 : Rat := ((170943846842318789353200018066852587187835738692916319667093521925186834472134834750390625 : Rat) / 319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361)
def q11EdgeS005G015082F04LogP5 : Rat := ((3475896539368376240830021617272706110449037116746894876381000177183023156855009117555620643751634389210947265625 : Rat) / 1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049)
def q11EdgeS005G015082F04LogP6 : Rat := ((70677342153985471020644839761858849955464849661131482611644621154336958361826169088422321815468874714100230839408889194945078369140625 : Rat) / 5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641)
theorem q11EdgeS005G015082F04LogH6_exact : hsum (q11EdgeS005G015082F04LogY ^ 2) 6 0 = q11EdgeS005G015082F04LogH6 := by
  have hBridge1 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge8 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082F04LogH5_exact : hsum (q11EdgeS005G015082F04LogY ^ 2) 5 1 = q11EdgeS005G015082F04LogH5 := by
  have hBridge1 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge8 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20333557501923986796025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4228893947378329471970809 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH6)) = q11EdgeS005G015082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 5 0 q11EdgeS005G015082F04LogH6 q11EdgeS005G015082F04LogH5 q11EdgeS005G015082F04LogH6_exact hBridge32
theorem q11EdgeS005G015082F04LogH4_exact : hsum (q11EdgeS005G015082F04LogY ^ 2) 4 2 = q11EdgeS005G015082F04LogH4 := by
  have hBridge1 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge8 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F04LogH4 = N3.frac (4245530494425358188440284) (38060045526404965247737281) := by simp only [q11EdgeS005G015082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20333557501923986796025 : Int) * (1 : Int) * (4228893947378329471970809 : Int) = (1848505227447635163275 : Int) * 4228893947378329471970809 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH5) = N3.frac (1848505227447635163275) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38060045526404965247737281 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4228893947378329471970809 + (1848505227447635163275 : Int) * 9) * (38060045526404965247737281 : Int) = (4245530494425358188440284 : Int) * 9 * 4228893947378329471970809 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH5)) = N3.frac (4245530494425358188440284) (38060045526404965247737281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38060045526404965247737281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38060045526404965247737281 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4245530494425358188440284 : Int) * 38060045526404965247737281 = (4245530494425358188440284 : Int) * 38060045526404965247737281 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH5)) = q11EdgeS005G015082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 4 1 q11EdgeS005G015082F04LogH5 q11EdgeS005G015082F04LogH4 q11EdgeS005G015082F04LogH5_exact hBridge32
theorem q11EdgeS005G015082F04LogH3_exact : hsum (q11EdgeS005G015082F04LogY ^ 2) 3 3 = q11EdgeS005G015082F04LogH3 := by
  have hBridge1 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge8 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F04LogH3 = N3.frac (161556183332599611697664280441915355916335340528029) (1126663273144903361938638993869721300624292531212303) := by simp only [q11EdgeS005G015082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F04LogH4 = N3.frac (4245530494425358188440284) (38060045526404965247737281) := by simp only [q11EdgeS005G015082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38060045526404965247737281 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (160951896163557623134091284838531614374898933030329 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20333557501923986796025 : Int) * (4245530494425358188440284 : Int) * (160951896163557623134091284838531614374898933030329 : Int) = (86326738434569794796142229054820220205201071100 : Int) * 4228893947378329471970809 * 38060045526404965247737281 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH4) = N3.frac (86326738434569794796142229054820220205201071100) (160951896163557623134091284838531614374898933030329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (160951896163557623134091284838531614374898933030329 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1126663273144903361938638993869721300624292531212303 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 160951896163557623134091284838531614374898933030329 + (86326738434569794796142229054820220205201071100 : Int) * 7) * (1126663273144903361938638993869721300624292531212303 : Int) = (161556183332599611697664280441915355916335340528029 : Int) * 7 * 160951896163557623134091284838531614374898933030329 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH4)) = N3.frac (161556183332599611697664280441915355916335340528029) (1126663273144903361938638993869721300624292531212303) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1126663273144903361938638993869721300624292531212303 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1126663273144903361938638993869721300624292531212303 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (161556183332599611697664280441915355916335340528029 : Int) * 1126663273144903361938638993869721300624292531212303 = (161556183332599611697664280441915355916335340528029 : Int) * 1126663273144903361938638993869721300624292531212303 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH4)) = q11EdgeS005G015082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 3 2 q11EdgeS005G015082F04LogH4 q11EdgeS005G015082F04LogH3 q11EdgeS005G015082F04LogH4_exact hBridge32
theorem q11EdgeS005G015082F04LogH2_exact : hsum (q11EdgeS005G015082F04LogY ^ 2) 2 4 = q11EdgeS005G015082F04LogH2 := by
  have hBridge1 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge8 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F04LogH2 = N3.frac (4780964556253863341382476492880262625245836580146569935815258889852489086752) (23822697482679697012100376337003659138490150459916537789252556953076988315635) := by simp only [q11EdgeS005G015082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F04LogH3 = N3.frac (161556183332599611697664280441915355916335340528029) (1126663273144903361938638993869721300624292531212303) := by simp only [q11EdgeS005G015082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1126663273144903361938638993869721300624292531212303 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4764539496535939402420075267400731827698030091983307557850511390615397663127 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20333557501923986796025 : Int) * (161556183332599611697664280441915355916335340528029 : Int) * (4764539496535939402420075267400731827698030091983307557850511390615397663127 : Int) = (3285011943584787792480245095906159509561297632652475592949499847418284725 : Int) * 4228893947378329471970809 * 1126663273144903361938638993869721300624292531212303 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH3) = N3.frac (3285011943584787792480245095906159509561297632652475592949499847418284725) (4764539496535939402420075267400731827698030091983307557850511390615397663127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4764539496535939402420075267400731827698030091983307557850511390615397663127 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23822697482679697012100376337003659138490150459916537789252556953076988315635 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4764539496535939402420075267400731827698030091983307557850511390615397663127 + (3285011943584787792480245095906159509561297632652475592949499847418284725 : Int) * 5) * (23822697482679697012100376337003659138490150459916537789252556953076988315635 : Int) = (4780964556253863341382476492880262625245836580146569935815258889852489086752 : Int) * 5 * 4764539496535939402420075267400731827698030091983307557850511390615397663127 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH3)) = N3.frac (4780964556253863341382476492880262625245836580146569935815258889852489086752) (23822697482679697012100376337003659138490150459916537789252556953076988315635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23822697482679697012100376337003659138490150459916537789252556953076988315635 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23822697482679697012100376337003659138490150459916537789252556953076988315635 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4780964556253863341382476492880262625245836580146569935815258889852489086752 : Int) * 23822697482679697012100376337003659138490150459916537789252556953076988315635 = (4780964556253863341382476492880262625245836580146569935815258889852489086752 : Int) * 23822697482679697012100376337003659138490150459916537789252556953076988315635 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH3)) = q11EdgeS005G015082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 2 3 q11EdgeS005G015082F04LogH3 q11EdgeS005G015082F04LogH2 q11EdgeS005G015082F04LogH3_exact hBridge32
theorem q11EdgeS005G015082F04LogH1_exact : hsum (q11EdgeS005G015082F04LogY ^ 2) 1 5 = q11EdgeS005G015082F04LogH1 := by
  have hBridge1 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge8 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F04LogH1 = N3.frac (6735686883192458791759380921097939846670223971479383684053896542108686402314280916229384153670638741) (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743) := by simp only [q11EdgeS005G015082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F04LogH2 = N3.frac (4780964556253863341382476492880262625245836580146569935815258889852489086752) (23822697482679697012100376337003659138490150459916537789252556953076988315635) := by simp only [q11EdgeS005G015082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23822697482679697012100376337003659138490150459916537789252556953076988315635 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20333557501923986796025 : Int) * (4780964556253863341382476492880262625245836580146569935815258889852489086752 : Int) * (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 : Int) = (19442803543849685505527734333418766489430748990064186123495563645980908642277493820578251750752160 : Int) * 4228893947378329471970809 * 23822697482679697012100376337003659138490150459916537789252556953076988315635 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH2) = N3.frac (19442803543849685505527734333418766489430748990064186123495563645980908642277493820578251750752160) (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 + (19442803543849685505527734333418766489430748990064186123495563645980908642277493820578251750752160 : Int) * 3) * (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 : Int) = (6735686883192458791759380921097939846670223971479383684053896542108686402314280916229384153670638741 : Int) * 3 * 20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH2)) = N3.frac (6735686883192458791759380921097939846670223971479383684053896542108686402314280916229384153670638741) (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6735686883192458791759380921097939846670223971479383684053896542108686402314280916229384153670638741 : Int) * 20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 = (6735686883192458791759380921097939846670223971479383684053896542108686402314280916229384153670638741 : Int) * 20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH2)) = q11EdgeS005G015082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 1 4 q11EdgeS005G015082F04LogH2 q11EdgeS005G015082F04LogH1 q11EdgeS005G015082F04LogH2_exact hBridge32
theorem q11EdgeS005G015082F04LogH0_exact : hsum (q11EdgeS005G015082F04LogY ^ 2) 0 6 = q11EdgeS005G015082F04LogH0 := by
  have hBridge1 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge8 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F04LogH0 = N3.frac (85343812289178975055093630779466346905046752554672378211690798393143964454199917529743833997493032026456803477194427298246612) (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087) := by simp only [q11EdgeS005G015082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F04LogH1 = N3.frac (6735686883192458791759380921097939846670223971479383684053896542108686402314280916229384153670638741) (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743) := by simp only [q11EdgeS005G015082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20333557501923986796025 : Int) * (6735686883192458791759380921097939846670223971479383684053896542108686402314280916229384153670638741 : Int) * (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 : Int) = (136960476554349017034040975337746896974930921272777632187927508831642663502394082129813003363368743143630785974411829804525 : Int) * 4228893947378329471970809 * 20148732238945827318761559560293563240542379667467958493791202935388116481016010267226417705759659743 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH1) = N3.frac (136960476554349017034040975337746896974930921272777632187927508831642663502394082129813003363368743143630785974411829804525) (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 + (136960476554349017034040975337746896974930921272777632187927508831642663502394082129813003363368743143630785974411829804525 : Int) * 1) * (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 : Int) = (85343812289178975055093630779466346905046752554672378211690798393143964454199917529743833997493032026456803477194427298246612 : Int) * 1 * 85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH1)) = N3.frac (85343812289178975055093630779466346905046752554672378211690798393143964454199917529743833997493032026456803477194427298246612) (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (85343812289178975055093630779466346905046752554672378211690798393143964454199917529743833997493032026456803477194427298246612 : Int) * 85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 = (85343812289178975055093630779466346905046752554672378211690798393143964454199917529743833997493032026456803477194427298246612 : Int) * 85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082F04LogY ^ 2) * q11EdgeS005G015082F04LogH1)) = q11EdgeS005G015082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 0 5 q11EdgeS005G015082F04LogH1 q11EdgeS005G015082F04LogH0 q11EdgeS005G015082F04LogH1_exact hBridge32
theorem q11EdgeS005G015082F04LogP0_exact : (q11EdgeS005G015082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082F04LogP0 := by
  have hBridge1 : q11EdgeS005G015082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082F04LogP1_exact : (q11EdgeS005G015082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082F04LogP1 := by
  have hBridge1 : q11EdgeS005G015082F04LogP1 = N3.frac (20333557501923986796025) (4228893947378329471970809) := by simp only [q11EdgeS005G015082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge10 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (20333557501923986796025 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 1 * 4228893947378329471970809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F04LogP0 * (q11EdgeS005G015082F04LogY ^ 2)) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20333557501923986796025 : Int) * 4228893947378329471970809 = (20333557501923986796025 : Int) * 4228893947378329471970809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F04LogP0 * (q11EdgeS005G015082F04LogY ^ 2)) = q11EdgeS005G015082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 0 q11EdgeS005G015082F04LogP0 q11EdgeS005G015082F04LogP1 q11EdgeS005G015082F04LogP0_exact hBridge19
theorem q11EdgeS005G015082F04LogP2_exact : (q11EdgeS005G015082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082F04LogP2 := by
  have hBridge1 : q11EdgeS005G015082F04LogP2 = N3.frac (413453560684049242296131943066278544955800625) (17883544018173069237121253870947957152766548114481) := by simp only [q11EdgeS005G015082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F04LogP1 = N3.frac (20333557501923986796025) (4228893947378329471970809) := by simp only [q11EdgeS005G015082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge10 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge9.trans hBridge8
  have hInt11 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17883544018173069237121253870947957152766548114481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20333557501923986796025 : Int) * (20333557501923986796025 : Int) * (17883544018173069237121253870947957152766548114481 : Int) = (413453560684049242296131943066278544955800625 : Int) * 4228893947378329471970809 * 4228893947378329471970809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F04LogP1 * (q11EdgeS005G015082F04LogY ^ 2)) = N3.frac (413453560684049242296131943066278544955800625) (17883544018173069237121253870947957152766548114481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17883544018173069237121253870947957152766548114481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17883544018173069237121253870947957152766548114481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (413453560684049242296131943066278544955800625 : Int) * 17883544018173069237121253870947957152766548114481 = (413453560684049242296131943066278544955800625 : Int) * 17883544018173069237121253870947957152766548114481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F04LogP1 * (q11EdgeS005G015082F04LogY ^ 2)) = q11EdgeS005G015082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 1 q11EdgeS005G015082F04LogP1 q11EdgeS005G015082F04LogP2 q11EdgeS005G015082F04LogP1_exact hBridge19
theorem q11EdgeS005G015082F04LogP3_exact : (q11EdgeS005G015082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082F04LogP3 := by
  have hBridge1 : q11EdgeS005G015082F04LogP3 = N3.frac (8406981750544333792585462700933564916265853938903147269732442515625) (75627611056126022260636115355567171868222699872750913616674783978022185129) := by simp only [q11EdgeS005G015082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F04LogP2 = N3.frac (413453560684049242296131943066278544955800625) (17883544018173069237121253870947957152766548114481) := by simp only [q11EdgeS005G015082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge10 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge9.trans hBridge8
  have hInt11 : (17883544018173069237121253870947957152766548114481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (75627611056126022260636115355567171868222699872750913616674783978022185129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (413453560684049242296131943066278544955800625 : Int) * (20333557501923986796025 : Int) * (75627611056126022260636115355567171868222699872750913616674783978022185129 : Int) = (8406981750544333792585462700933564916265853938903147269732442515625 : Int) * 17883544018173069237121253870947957152766548114481 * 4228893947378329471970809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F04LogP2 * (q11EdgeS005G015082F04LogY ^ 2)) = N3.frac (8406981750544333792585462700933564916265853938903147269732442515625) (75627611056126022260636115355567171868222699872750913616674783978022185129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75627611056126022260636115355567171868222699872750913616674783978022185129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (75627611056126022260636115355567171868222699872750913616674783978022185129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8406981750544333792585462700933564916265853938903147269732442515625 : Int) * 75627611056126022260636115355567171868222699872750913616674783978022185129 = (8406981750544333792585462700933564916265853938903147269732442515625 : Int) * 75627611056126022260636115355567171868222699872750913616674783978022185129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F04LogP2 * (q11EdgeS005G015082F04LogY ^ 2)) = q11EdgeS005G015082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 2 q11EdgeS005G015082F04LogP2 q11EdgeS005G015082F04LogP3 q11EdgeS005G015082F04LogP2_exact hBridge19
theorem q11EdgeS005G015082F04LogP4_exact : (q11EdgeS005G015082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082F04LogP4 := by
  have hBridge1 : q11EdgeS005G015082F04LogP4 = N3.frac (170943846842318789353200018066852587187835738692916319667093521925186834472134834750390625) (319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361) := by simp only [q11EdgeS005G015082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F04LogP3 = N3.frac (8406981750544333792585462700933564916265853938903147269732442515625) (75627611056126022260636115355567171868222699872750913616674783978022185129) := by simp only [q11EdgeS005G015082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge10 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge9.trans hBridge8
  have hInt11 : (75627611056126022260636115355567171868222699872750913616674783978022185129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8406981750544333792585462700933564916265853938903147269732442515625 : Int) * (20333557501923986796025 : Int) * (319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361 : Int) = (170943846842318789353200018066852587187835738692916319667093521925186834472134834750390625 : Int) * 75627611056126022260636115355567171868222699872750913616674783978022185129 * 4228893947378329471970809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F04LogP3 * (q11EdgeS005G015082F04LogY ^ 2)) = N3.frac (170943846842318789353200018066852587187835738692916319667093521925186834472134834750390625) (319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (170943846842318789353200018066852587187835738692916319667093521925186834472134834750390625 : Int) * 319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361 = (170943846842318789353200018066852587187835738692916319667093521925186834472134834750390625 : Int) * 319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F04LogP3 * (q11EdgeS005G015082F04LogY ^ 2)) = q11EdgeS005G015082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 3 q11EdgeS005G015082F04LogP3 q11EdgeS005G015082F04LogP4 q11EdgeS005G015082F04LogP3_exact hBridge19
theorem q11EdgeS005G015082F04LogP5_exact : (q11EdgeS005G015082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082F04LogP5 := by
  have hBridge1 : q11EdgeS005G015082F04LogP5 = N3.frac (3475896539368376240830021617272706110449037116746894876381000177183023156855009117555620643751634389210947265625) (1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049) := by simp only [q11EdgeS005G015082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F04LogP4 = N3.frac (170943846842318789353200018066852587187835738692916319667093521925186834472134834750390625) (319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361) := by simp only [q11EdgeS005G015082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge10 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge9.trans hBridge8
  have hInt11 : (319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (170943846842318789353200018066852587187835738692916319667093521925186834472134834750390625 : Int) * (20333557501923986796025 : Int) * (1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049 : Int) = (3475896539368376240830021617272706110449037116746894876381000177183023156855009117555620643751634389210947265625 : Int) * 319821146649933766964469199369739099056228248689967595139542903736319309222476353448038376281899361 * 4228893947378329471970809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F04LogP4 * (q11EdgeS005G015082F04LogY ^ 2)) = N3.frac (3475896539368376240830021617272706110449037116746894876381000177183023156855009117555620643751634389210947265625) (1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3475896539368376240830021617272706110449037116746894876381000177183023156855009117555620643751634389210947265625 : Int) * 1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049 = (3475896539368376240830021617272706110449037116746894876381000177183023156855009117555620643751634389210947265625 : Int) * 1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F04LogP4 * (q11EdgeS005G015082F04LogY ^ 2)) = q11EdgeS005G015082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 4 q11EdgeS005G015082F04LogP4 q11EdgeS005G015082F04LogP5 q11EdgeS005G015082F04LogP4_exact hBridge19
theorem q11EdgeS005G015082F04LogP6_exact : (q11EdgeS005G015082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082F04LogP6 := by
  have hBridge1 : q11EdgeS005G015082F04LogP6 = N3.frac (70677342153985471020644839761858849955464849661131482611644621154336958361826169088422321815468874714100230839408889194945078369140625) (5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641) := by simp only [q11EdgeS005G015082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F04LogP5 = N3.frac (3475896539368376240830021617272706110449037116746894876381000177183023156855009117555620643751634389210947265625) (1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049) := by simp only [q11EdgeS005G015082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge10 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge9.trans hBridge8
  have hInt11 : (1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3475896539368376240830021617272706110449037116746894876381000177183023156855009117555620643751634389210947265625 : Int) * (20333557501923986796025 : Int) * (5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641 : Int) = (70677342153985471020644839761858849955464849661131482611644621154336958361826169088422321815468874714100230839408889194945078369140625 : Int) * 1352489711311502000604120473081406349334473359260311120309569379116068599852341642025619380859201004497034487162222467753049 * 4228893947378329471970809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F04LogP5 * (q11EdgeS005G015082F04LogY ^ 2)) = N3.frac (70677342153985471020644839761858849955464849661131482611644621154336958361826169088422321815468874714100230839408889194945078369140625) (5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70677342153985471020644839761858849955464849661131482611644621154336958361826169088422321815468874714100230839408889194945078369140625 : Int) * 5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641 = (70677342153985471020644839761858849955464849661131482611644621154336958361826169088422321815468874714100230839408889194945078369140625 : Int) * 5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F04LogP5 * (q11EdgeS005G015082F04LogY ^ 2)) = q11EdgeS005G015082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04LogY ^ 2) 5 q11EdgeS005G015082F04LogP5 q11EdgeS005G015082F04LogP6 q11EdgeS005G015082F04LogP5_exact hBridge19
def q11EdgeS005G015082F04LogPositive : QI := ⟨((3657888233239 : Rat) / 1099511627776), ((1828944116621 : Rat) / 549755813888)⟩
theorem q11EdgeS005G015082F04LogPositive_exact : logPos q11EdgeS005G015082F04LogArgument q11EdgeS005G015082F04LogK = q11EdgeS005G015082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082F04LogArgument q11EdgeS005G015082F04LogK q11EdgeS005G015082F04LogDown q11EdgeS005G015082F04LogUp q11EdgeS005G015082F04LogY q11EdgeS005G015082F04LogH0 q11EdgeS005G015082F04LogP6 q11EdgeS005G015082F04LogPositive
    q11EdgeS005G015082F04LogDown_exact q11EdgeS005G015082F04LogUp_exact q11EdgeS005G015082F04LogY_exact q11EdgeS005G015082F04LogH0_exact q11EdgeS005G015082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F04LogDown = N3.frac (956915844171) (1099511627776) := by simp only [q11EdgeS005G015082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082F04LogUp = N3.frac (239228961043) (274877906944) := by simp only [q11EdgeS005G015082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082F04LogY = N3.frac (-142595783605) (2056427471947) := by simp only [q11EdgeS005G015082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082F04LogH0 = N3.frac (85343812289178975055093630779466346905046752554672378211690798393143964454199917529743833997493032026456803477194427298246612) (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087) := by simp only [q11EdgeS005G015082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082F04LogP6 = N3.frac (70677342153985471020644839761858849955464849661131482611644621154336958361826169088422321815468874714100230839408889194945078369140625) (5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641) := by simp only [q11EdgeS005G015082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (956915844171 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2056427471947 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-142595783605 : Int) * 1 < (0 : Int) * 2056427471947 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G015082F04LogY) = N3.frac (142595783605) (2056427471947) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142595783605) (2056427471947))
  have hInt18 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-142595783605 : Int) * (85343812289178975055093630779466346905046752554672378211690798393143964454199917529743833997493032026456803477194427298246612 : Int) * (175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389 : Int) = (-12169667789213504810071824327642550680651908209694043375144977968838438470922903373480197903789558507339968983514028107532678680676396260 : Int) * 2056427471947 * 85206851812624626038059589804128600008071821633399600579502870884312321790697523447614020994129663283313172691220015468442087 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogH0) = N3.frac (-12169667789213504810071824327642550680651908209694043375144977968838438470922903373480197903789558507339968983514028107532678680676396260) (175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-12169667789213504810071824327642550680651908209694043375144977968838438470922903373480197903789558507339968983514028107532678680676396260 : Int) * (175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389 : Int) = (-24339335578427009620143648655285101361303816419388086750289955937676876941845806746960395807579117014679937967028056215065357361352792520 : Int) * 1 * 175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogH0)) = N3.frac (-24339335578427009620143648655285101361303816419388086750289955937676876941845806746960395807579117014679937967028056215065357361352792520) (175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11761810040139752048681678215096698946145491101373112357995929836930071253723469982534369062860896335008096344820217276997835855022203546899154216291810837980027 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (142595783605 : Int) * (70677342153985471020644839761858849955464849661131482611644621154336958361826169088422321815468874714100230839408889194945078369140625 : Int) * (11761810040139752048681678215096698946145491101373112357995929836930071253723469982534369062860896335008096344820217276997835855022203546899154216291810837980027 : Int) = (10078290987566256813973870058241924300803629589462562473942896651286038221816859699958809512450270400344692759056897469755811054985742872314453125 : Int) * 2056427471947 * 5719535554056674960159587864125342273653565663840125618677523918392770830187726084090321151534238673134887489237143547519873077751198618503948746641 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) = N3.frac (10078290987566256813973870058241924300803629589462562473942896651286038221816859699958809512450270400344692759056897469755811054985742872314453125) (11761810040139752048681678215096698946145491101373112357995929836930071253723469982534369062860896335008096344820217276997835855022203546899154216291810837980027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2056427471947 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-142595783605 : Int) * (-142595783605 : Int) * (4228893947378329471970809 : Int) = (20333557501923986796025 : Int) * 2056427471947 * 2056427471947 := by decide +kernel
  have hBridge37 : (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) = N3.frac (20333557501923986796025) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G015082F04LogY ^ 2) = (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogY) := pow_two q11EdgeS005G015082F04LogY
  have hBridge39 : (q11EdgeS005G015082F04LogY ^ 2) = N3.frac (20333557501923986796025) (4228893947378329471970809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4228893947378329471970809 - (20333557501923986796025 : Int) * 1) * (4228893947378329471970809 : Int) = (4208560389876405485174784 : Int) * 1 * 4228893947378329471970809 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2)) = N3.frac (4208560389876405485174784) (4228893947378329471970809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11761810040139752048681678215096698946145491101373112357995929836930071253723469982534369062860896335008096344820217276997835855022203546899154216291810837980027 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4228893947378329471970809 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (11705256377703702170062022035057980370882287951889627027194233590882417060334100913119490178445280293835119232122700116103146173677589471517646019753665942781952 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4208560389876405485174784 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (10078290987566256813973870058241924300803629589462562473942896651286038221816859699958809512450270400344692759056897469755811054985742872314453125 : Int) * 4228893947378329471970809 * (11705256377703702170062022035057980370882287951889627027194233590882417060334100913119490178445280293835119232122700116103146173677589471517646019753665942781952 : Int) = (10078290987566256813973870058241924300803629589462562473942896651286038221816859699958809512450270400344692759056897469755811054985742872314453125 : Int) * 11761810040139752048681678215096698946145491101373112357995929836930071253723469982534369062860896335008096344820217276997835855022203546899154216291810837980027 * (4208560389876405485174784 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) / ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2))) = N3.frac (10078290987566256813973870058241924300803629589462562473942896651286038221816859699958809512450270400344692759056897469755811054985742872314453125) (11705256377703702170062022035057980370882287951889627027194233590882417060334100913119490178445280293835119232122700116103146173677589471517646019753665942781952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11705256377703702170062022035057980370882287951889627027194233590882417060334100913119490178445280293835119232122700116103146173677589471517646019753665942781952 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5852628188851851085031011017528990185441143975944813513597116795441208530167050456559745089222640146917559616061350058051573086838794735758823009876832971390976 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (10078290987566256813973870058241924300803629589462562473942896651286038221816859699958809512450270400344692759056897469755811054985742872314453125 : Int) * (5852628188851851085031011017528990185441143975944813513597116795441208530167050456559745089222640146917559616061350058051573086838794735758823009876832971390976 : Int) = (10078290987566256813973870058241924300803629589462562473942896651286038221816859699958809512450270400344692759056897469755811054985742872314453125 : Int) * 1 * 11705256377703702170062022035057980370882287951889627027194233590882417060334100913119490178445280293835119232122700116103146173677589471517646019753665942781952 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) / ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2)))) = N3.frac (10078290987566256813973870058241924300803629589462562473942896651286038221816859699958809512450270400344692759056897469755811054985742872314453125) (5852628188851851085031011017528990185441143975944813513597116795441208530167050456559745089222640146917559616061350058051573086838794735758823009876832971390976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G015082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G015082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G015082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G015082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((239228961043 : Int) * 1099511627776 - (956915844171 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G015082F04LogUp - q11EdgeS005G015082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (956915844171 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (956915844171 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (956915844171 : Int) = (1 : Int) * 1099511627776 * (956915844171 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082F04LogUp - q11EdgeS005G015082F04LogDown) / q11EdgeS005G015082F04LogDown) = N3.frac (1) (956915844171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5852628188851851085031011017528990185441143975944813513597116795441208530167050456559745089222640146917559616061350058051573086838794735758823009876832971390976 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-24339335578427009620143648655285101361303816419388086750289955937676876941845806746960395807579117014679937967028056215065357361352792520 : Int) * 5852628188851851085031011017528990185441143975944813513597116795441208530167050456559745089222640146917559616061350058051573086838794735758823009876832971390976 - (10078290987566256813973870058241924300803629589462562473942896651286038221816859699958809512450270400344692759056897469755811054985742872314453125 : Int) * 175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389) * (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 : Int) = (-2438894372173302683003955592902523819464582909952842795019362403033101044343066514998500552108357335989775136167527152660331549990494330687359911648656435926415 : Int) * 175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389 * 5852628188851851085031011017528990185441143975944813513597116795441208530167050456559745089222640146917559616061350058051573086838794735758823009876832971390976 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) / ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2))))) = N3.frac (-2438894372173302683003955592902523819464582909952842795019362403033101044343066514998500552108357335989775136167527152660331549990494330687359911648656435926415) (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G015082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-2438894372173302683003955592902523819464582909952842795019362403033101044343066514998500552108357335989775136167527152660331549990494330687359911648656435926415 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928) * (1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000 : Int) = (5570611624465131102483121670155351403101692527376666128865203681673056096396608148582947664121954682716547928349072858180921255327146150442773910549860091603475347146836612513 : Int) * 17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) / ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2))))) + ((q11EdgeS005G015082F04LogK : Rat) * L2.lo)) = N3.frac (5570611624465131102483121670155351403101692527376666128865203681673056096396608148582947664121954682716547928349072858180921255327146150442773910549860091603475347146836612513) (1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5852628188851851085031011017528990185441143975944813513597116795441208530167050456559745089222640146917559616061350058051573086838794735758823009876832971390976 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-24339335578427009620143648655285101361303816419388086750289955937676876941845806746960395807579117014679937967028056215065357361352792520 : Int) * 5852628188851851085031011017528990185441143975944813513597116795441208530167050456559745089222640146917559616061350058051573086838794735758823009876832971390976 + (10078290987566256813973870058241924300803629589462562473942896651286038221816859699958809512450270400344692759056897469755811054985742872314453125 : Int) * 175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389) * (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 : Int) = (-2438894372173242213258030195361639976244233458407037973241825627658257386963158798769169650950157583132700434545125084503777208605675795821029997191422549207665 : Int) * 175221710865598314262323152866243993817879499955579044838946644958655140201626068205130656881989447193226055347689414852934595927986633389 * 5852628188851851085031011017528990185441143975944813513597116795441208530167050456559745089222640146917559616061350058051573086838794735758823009876832971390976 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) / ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2))))) = N3.frac (-2438894372173242213258030195361639976244233458407037973241825627658257386963158798769169650950157583132700434545125084503777208605675795821029997191422549207665) (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (956915844171 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2438894372173242213258030195361639976244233458407037973241825627658257386963158798769169650950157583132700434545125084503777208605675795821029997191422549207665 : Int) * 956915844171 + (1 : Int) * 17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928) * (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 : Int) = (-2438894372154893802921313087887856307056109990440763690395275186202685432928901193300320186655462534825740781800298572645103545923253408276339958662669259549297 : Int) * 17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 * 956915844171 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) / ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2))))) + ((q11EdgeS005G015082F04LogUp - q11EdgeS005G015082F04LogDown) / q11EdgeS005G015082F04LogDown)) = N3.frac (-2438894372154893802921313087887856307056109990440763690395275186202685432928901193300320186655462534825740781800298572645103545923253408276339958662669259549297) (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G015082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2438894372154893802921313087887856307056109990440763690395275186202685432928901193300320186655462534825740781800298572645103545923253408276339958662669259549297 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928) * (1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000 : Int) = (5570611624466886710104355794133722573020128395141617258531122449265446902033788674708836344904787835297994626605142821847740961128934592413770152051531796602779197811752888927 : Int) * 17557884566555553255093033052586970556323431927834440540791350386323625590501151369679235267667920440752678848184050174154719260516384207276469029630498914172928 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) / ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2))))) + ((q11EdgeS005G015082F04LogUp - q11EdgeS005G015082F04LogDown) / q11EdgeS005G015082F04LogDown)) + ((q11EdgeS005G015082F04LogK : Rat) * L2.hi)) = N3.frac (5570611624466886710104355794133722573020128395141617258531122449265446902033788674708836344904787835297994626605142821847740961128934592413770152051531796602779197811752888927) (1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3657888233239 : Int) * 1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000 ≤ (5570611624465131102483121670155351403101692527376666128865203681673056096396608148582947664121954682716547928349072858180921255327146150442773910549860091603475347146836612513 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (5570611624465131102483121670155351403101692527376666128865203681673056096396608148582947664121954682716547928349072858180921255327146150442773910549860091603475347146836612513 : Int) * 1099511627776 < ((3657888233239 : Int)+1) * 1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) / ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2))))) + ((q11EdgeS005G015082F04LogK : Rat) * L2.lo))) = N3.frac (3657888233239) 1099511627776 := root129_rdn_cert (3657888233239 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3657888233242 : Int)-1) * 1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000 < (5570611624466886710104355794133722573020128395141617258531122449265446902033788674708836344904787835297994626605142821847740961128934592413770152051531796602779197811752888927 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (5570611624466886710104355794133722573020128395141617258531122449265446902033788674708836344904787835297994626605142821847740961128934592413770152051531796602779197811752888927 : Int) * 1099511627776 ≤ (3657888233242 : Int) * 1674450356154971433171561532267281585342734520705646566466460264809000548410525452583240057722847026896732220476536767402145315219534321525236990893411532800000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) / ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2))))) + ((q11EdgeS005G015082F04LogUp - q11EdgeS005G015082F04LogDown) / q11EdgeS005G015082F04LogDown)) + ((q11EdgeS005G015082F04LogK : Rat) * L2.hi))) = N3.frac (3657888233242) 1099511627776 := root129_rup_cert (3657888233242 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G015082F04LogPositive.lo = N3.frac (3657888233239) (1099511627776) := by simp only [q11EdgeS005G015082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G015082F04LogPositive.hi = N3.frac (1828944116621) (549755813888) := by simp only [q11EdgeS005G015082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3657888233239 : Int) * 1099511627776 = (3657888233239 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) / ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2))))) + ((q11EdgeS005G015082F04LogK : Rat) * L2.lo))) = q11EdgeS005G015082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3657888233242 : Int) * 549755813888 = (1828944116621 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G015082F04LogY * q11EdgeS005G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F04LogY) * q11EdgeS005G015082F04LogP6) / ((1 : Rat) - (q11EdgeS005G015082F04LogY ^ 2))))) + ((q11EdgeS005G015082F04LogUp - q11EdgeS005G015082F04LogDown) / q11EdgeS005G015082F04LogDown)) + ((q11EdgeS005G015082F04LogK : Rat) * L2.hi))) = q11EdgeS005G015082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G015082F04LogValue : QI := ⟨((3657888233239 : Rat) / 1099511627776), ((1828944116621 : Rat) / 549755813888)⟩
theorem q11EdgeS005G015082F04LogValue_exact : logI q11EdgeS005G015082F04LogArgument = q11EdgeS005G015082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082F04LogArgument q11EdgeS005G015082F04LogK q11EdgeS005G015082F04LogPositive q11EdgeS005G015082F04LogValue q11EdgeS005G015082F04LogK_exact q11EdgeS005G015082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F04LogArgument = N3.frac (4248166451758832786642360110754080841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (4248166451758832786642360110754080841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082F04LogPositive.lo = N3.frac (3657888233239) (1099511627776) := by simp only [q11EdgeS005G015082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082F04LogPositive.hi = N3.frac (1828944116621) (549755813888) := by simp only [q11EdgeS005G015082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082F04LogValue.lo = N3.frac (3657888233239) (1099511627776) := by simp only [q11EdgeS005G015082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082F04LogValue.hi = N3.frac (1828944116621) (549755813888) := by simp only [q11EdgeS005G015082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3657888233239 : Int) * 1099511627776 = (3657888233239 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082F04LogPositive.lo = q11EdgeS005G015082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1828944116621 : Int) * 549755813888 = (1828944116621 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082F04LogPositive.hi = q11EdgeS005G015082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082F04AtanMagnitude : Rat := ((2018437002295760029 : Rat) / 417227179750000000)
def q11EdgeS005G015082F04AtanReduced : Rat := ((417227179750000000 : Rat) / 2018437002295760029)
def q11EdgeS005G015082F04AtanRatio : Rat := ((-349528283295760029 : Rat) / 8490975188933040116)
def q11EdgeS005G015082F04AtanDown : Rat := ((-45261045189 : Rat) / 1099511627776)
def q11EdgeS005G015082F04AtanUp : Rat := ((-11315261297 : Rat) / 274877906944)
def q11EdgeS005G015082F04AtanIndex : Nat := 1
theorem q11EdgeS005G015082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082F04AtanArgument = q11EdgeS005G015082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082F04AtanArgument = N3.frac (2018437002295760029) (417227179750000000) := by simp only [q11EdgeS005G015082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 417227179750000000 ≤ (2018437002295760029 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G015082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082F04AtanMagnitude = N3.frac (2018437002295760029) (417227179750000000) := by simp only [q11EdgeS005G015082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2018437002295760029 : Int) * 417227179750000000 = (2018437002295760029 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082F04AtanArgument = q11EdgeS005G015082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082F04AtanMagnitude = q11EdgeS005G015082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G015082F04AtanMagnitude = N3.frac (2018437002295760029) (417227179750000000) := by simp only [q11EdgeS005G015082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 417227179750000000 < (2018437002295760029 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2018437002295760029 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2018437002295760029 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 417227179750000000 * (2018437002295760029 : Int) = (417227179750000000 : Int) * 1 * (2018437002295760029 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G015082F04AtanMagnitude) = N3.frac (417227179750000000) (2018437002295760029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G015082F04AtanReduced = N3.frac (417227179750000000) (2018437002295760029) := by simp only [q11EdgeS005G015082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2018437002295760029 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2018437002295760029 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (417227179750000000 : Int) * 2018437002295760029 = (417227179750000000 : Int) * 2018437002295760029 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G015082F04AtanMagnitude) = q11EdgeS005G015082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G015082F04AtanIndex_exact : atIdx q11EdgeS005G015082F04AtanReduced = q11EdgeS005G015082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G015082F04AtanReduced = N3.frac (417227179750000000) (2018437002295760029) := by simp only [q11EdgeS005G015082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2018437002295760029 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2018437002295760029 ≤ (417227179750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2018437002295760029 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (417227179750000000 : Int) * 8 < (3 : Int) * 2018437002295760029 := by decide +kernel
  have hBridge25 : q11EdgeS005G015082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G015082F04AtanIndex]
theorem q11EdgeS005G015082F04AtanRatio_exact : (q11EdgeS005G015082F04AtanReduced - (q11EdgeS005G015082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082F04AtanReduced * ((q11EdgeS005G015082F04AtanIndex : Rat) / 4)) = q11EdgeS005G015082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G015082F04AtanReduced = N3.frac (417227179750000000) (2018437002295760029) := by simp only [q11EdgeS005G015082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G015082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G015082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G015082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2018437002295760029 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8073748009183040116 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((417227179750000000 : Int) * 4 - (1 : Int) * 2018437002295760029) * (8073748009183040116 : Int) = (-349528283295760029 : Int) * 2018437002295760029 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082F04AtanReduced - ((q11EdgeS005G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-349528283295760029) (8073748009183040116) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2018437002295760029 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2018437002295760029 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (417227179750000000 : Int) * (1 : Int) * (2018437002295760029 : Int) = (104306794937500000 : Int) * 2018437002295760029 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F04AtanReduced * ((q11EdgeS005G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (104306794937500000) (2018437002295760029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2018437002295760029 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2018437002295760029 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2018437002295760029 + (104306794937500000 : Int) * 1) * (2018437002295760029 : Int) = (2122743797233260029 : Int) * 1 * 2018437002295760029 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082F04AtanReduced * ((q11EdgeS005G015082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2122743797233260029) (2018437002295760029) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8073748009183040116 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2018437002295760029 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8490975188933040116 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2122743797233260029 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-349528283295760029 : Int) * 2018437002295760029 * (8490975188933040116 : Int) = (-349528283295760029 : Int) * 8073748009183040116 * (2122743797233260029 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082F04AtanReduced - ((q11EdgeS005G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082F04AtanReduced * ((q11EdgeS005G015082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-349528283295760029) (8490975188933040116) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082F04AtanRatio = N3.frac (-349528283295760029) (8490975188933040116) := by simp only [q11EdgeS005G015082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8490975188933040116 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8490975188933040116 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-349528283295760029 : Int) * 8490975188933040116 = (-349528283295760029 : Int) * 8490975188933040116 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082F04AtanReduced - ((q11EdgeS005G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082F04AtanReduced * ((q11EdgeS005G015082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082F04AtanDown_exact : rdn q11EdgeS005G015082F04AtanRatio = q11EdgeS005G015082F04AtanDown := by
  have hBridge1 : q11EdgeS005G015082F04AtanRatio = N3.frac (-349528283295760029) (8490975188933040116) := by simp only [q11EdgeS005G015082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8490975188933040116 : Nat) := by decide +kernel
  have hInt3 : (-45261045189 : Int) * 8490975188933040116 ≤ (-349528283295760029 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-349528283295760029 : Int) * 1099511627776 < ((-45261045189 : Int)+1) * 8490975188933040116 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082F04AtanRatio) = N3.frac (-45261045189) 1099511627776 := root129_rdn_cert (-45261045189 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-45261045189 : Int) * 1099511627776 = (-45261045189 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082F04AtanRatio) = q11EdgeS005G015082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082F04AtanUp_exact : rup q11EdgeS005G015082F04AtanRatio = q11EdgeS005G015082F04AtanUp := by
  have hBridge1 : q11EdgeS005G015082F04AtanRatio = N3.frac (-349528283295760029) (8490975188933040116) := by simp only [q11EdgeS005G015082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8490975188933040116 : Nat) := by decide +kernel
  have hInt3 : ((-45261045188 : Int)-1) * 8490975188933040116 < (-349528283295760029 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-349528283295760029 : Int) * 1099511627776 ≤ (-45261045188 : Int) * 8490975188933040116 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082F04AtanRatio) = N3.frac (-45261045188) 1099511627776 := root129_rup_cert (-45261045188 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082F04AtanUp = N3.frac (-11315261297) (274877906944) := by simp only [q11EdgeS005G015082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-45261045188 : Int) * 274877906944 = (-11315261297 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082F04AtanRatio) = q11EdgeS005G015082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082F04AtanH0 : Rat := ((993605224844867263763862595348116794396460178286486830316128012617331724040774381386227421870179384440580413301163776334197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G015082F04AtanH1 : Rat := ((821519915893900431789561871971541606790770029820977211237477721987315992983498412580478580538171209 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G015082F04AtanH2 : Rat := ((135882771978796330942116127712678434007411105654276465754708766070031723077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G015082F04AtanH3 : Rat := ((16055359042356186589222179518933521896436194995735 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G015082F04AtanH4 : Rat := ((13279746955856514621356447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G015082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082F04AtanP1 : Rat := ((2048562211600700045721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G015082F04AtanP2 : Rat := ((4196607134798351348980866243191211490409841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G015082F04AtanP3 : Rat := ((8597010793281787776369520413295280285601735422353023041728340361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G015082F04AtanP4 : Rat := ((17611511443840427889780618687771603013394320266087000111101360377859478716714149645281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G015082F04AtanP5 : Rat := ((36078276833024785018605908281188734926537400292888722825195226313277928425864867753565127175098932631892601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G015082F04AtanP6 : Rat := ((73908594579803553958647879049577969469591184912793335539902833915234080450726476947263171676851044030963064223776995283461610321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G015082F04AtanH6_exact : hsum (-q11EdgeS005G015082F04AtanDown ^ 2) 6 0 = q11EdgeS005G015082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge8 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (-2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082F04AtanH5_exact : hsum (-q11EdgeS005G015082F04AtanDown ^ 2) 5 1 = q11EdgeS005G015082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge8 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (-2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2048562211600700045721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH6)) = q11EdgeS005G015082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F04AtanDown ^ 2) 5 0 q11EdgeS005G015082F04AtanH6 q11EdgeS005G015082F04AtanH5 q11EdgeS005G015082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a39a3d10e0259589 : q11EdgeS005G015082F04AtanH4 = N3.frac (13279746955856514621356447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanH4_exact : hsum (-q11EdgeS005G015082F04AtanDown ^ 2) 4 2 = q11EdgeS005G015082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge8 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (-2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F04AtanH4 = N3.frac (13279746955856514621356447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a39a3d10e0259589
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2048562211600700045721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2048562211600700045721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH5) = N3.frac (-2048562211600700045721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2048562211600700045721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279746955856514621356447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH5)) = N3.frac (13279746955856514621356447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279746955856514621356447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279746955856514621356447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH5)) = q11EdgeS005G015082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F04AtanDown ^ 2) 4 1 q11EdgeS005G015082F04AtanH5 q11EdgeS005G015082F04AtanH4 q11EdgeS005G015082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9739c12977649336 : q11EdgeS005G015082F04AtanH3 = N3.frac (16055359042356186589222179518933521896436194995735) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanH3_exact : hsum (-q11EdgeS005G015082F04AtanDown ^ 2) 3 3 = q11EdgeS005G015082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge8 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (-2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F04AtanH3 = N3.frac (16055359042356186589222179518933521896436194995735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9739c12977649336
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F04AtanH4 = N3.frac (13279746955856514621356447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a39a3d10e0259589
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2048562211600700045721 : Int) * (13279746955856514621356447 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3022709754820787288336234420798759968437568143 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH4) = N3.frac (-3022709754820787288336234420798759968437568143) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3022709754820787288336234420798759968437568143 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16055359042356186589222179518933521896436194995735 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH4)) = N3.frac (16055359042356186589222179518933521896436194995735) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16055359042356186589222179518933521896436194995735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16055359042356186589222179518933521896436194995735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH4)) = q11EdgeS005G015082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F04AtanDown ^ 2) 3 2 q11EdgeS005G015082F04AtanH4 q11EdgeS005G015082F04AtanH3 q11EdgeS005G015082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ed447814df0729ca : q11EdgeS005G015082F04AtanH2 = N3.frac (135882771978796330942116127712678434007411105654276465754708766070031723077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanH2_exact : hsum (-q11EdgeS005G015082F04AtanDown ^ 2) 2 4 = q11EdgeS005G015082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge8 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (-2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F04AtanH2 = N3.frac (135882771978796330942116127712678434007411105654276465754708766070031723077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed447814df0729ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F04AtanH3 = N3.frac (16055359042356186589222179518933521896436194995735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9739c12977649336
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2048562211600700045721 : Int) * (16055359042356186589222179518933521896436194995735 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-32890401827852487159555968905258342261030881029238804130982285899999935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH3) = N3.frac (-32890401827852487159555968905258342261030881029238804130982285899999935) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-32890401827852487159555968905258342261030881029238804130982285899999935 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135882771978796330942116127712678434007411105654276465754708766070031723077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH3)) = N3.frac (135882771978796330942116127712678434007411105654276465754708766070031723077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135882771978796330942116127712678434007411105654276465754708766070031723077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135882771978796330942116127712678434007411105654276465754708766070031723077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH3)) = q11EdgeS005G015082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F04AtanDown ^ 2) 2 3 q11EdgeS005G015082F04AtanH3 q11EdgeS005G015082F04AtanH2 q11EdgeS005G015082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_553d22681808c1e4 : q11EdgeS005G015082F04AtanH1 = N3.frac (821519915893900431789561871971541606790770029820977211237477721987315992983498412580478580538171209) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanH1_exact : hsum (-q11EdgeS005G015082F04AtanDown ^ 2) 1 5 = q11EdgeS005G015082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge8 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (-2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F04AtanH1 = N3.frac (821519915893900431789561871971541606790770029820977211237477721987315992983498412580478580538171209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_553d22681808c1e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F04AtanH2 = N3.frac (135882771978796330942116127712678434007411105654276465754708766070031723077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed447814df0729ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2048562211600700045721 : Int) * (135882771978796330942116127712678434007411105654276465754708766070031723077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-278364311883316644173828301245319110423737095444701730711099008079533814016066392787274310803517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH2) = N3.frac (-278364311883316644173828301245319110423737095444701730711099008079533814016066392787274310803517) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-278364311883316644173828301245319110423737095444701730711099008079533814016066392787274310803517 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821519915893900431789561871971541606790770029820977211237477721987315992983498412580478580538171209 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH2)) = N3.frac (821519915893900431789561871971541606790770029820977211237477721987315992983498412580478580538171209) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821519915893900431789561871971541606790770029820977211237477721987315992983498412580478580538171209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821519915893900431789561871971541606790770029820977211237477721987315992983498412580478580538171209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH2)) = q11EdgeS005G015082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F04AtanDown ^ 2) 1 4 q11EdgeS005G015082F04AtanH2 q11EdgeS005G015082F04AtanH1 q11EdgeS005G015082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06b5f3e9cabc6a76 : q11EdgeS005G015082F04AtanH0 = N3.frac (993605224844867263763862595348116794396460178286486830316128012617331724040774381386227421870179384440580413301163776334197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanH0_exact : hsum (-q11EdgeS005G015082F04AtanDown ^ 2) 0 6 = q11EdgeS005G015082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge8 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (-2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F04AtanH0 = N3.frac (993605224844867263763862595348116794396460178286486830316128012617331724040774381386227421870179384440580413301163776334197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06b5f3e9cabc6a76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F04AtanH1 = N3.frac (821519915893900431789561871971541606790770029820977211237477721987315992983498412580478580538171209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_553d22681808c1e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2048562211600700045721 : Int) * (821519915893900431789561871971541606790770029820977211237477721987315992983498412580478580538171209 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-560978218592543253666285873042777220476551952764222123675839650817610435709478546186039142673680662242307908344008615563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH1) = N3.frac (-560978218592543253666285873042777220476551952764222123675839650817610435709478546186039142673680662242307908344008615563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-560978218592543253666285873042777220476551952764222123675839650817610435709478546186039142673680662242307908344008615563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993605224844867263763862595348116794396460178286486830316128012617331724040774381386227421870179384440580413301163776334197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH1)) = N3.frac (993605224844867263763862595348116794396460178286486830316128012617331724040774381386227421870179384440580413301163776334197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993605224844867263763862595348116794396460178286486830316128012617331724040774381386227421870179384440580413301163776334197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993605224844867263763862595348116794396460178286486830316128012617331724040774381386227421870179384440580413301163776334197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082F04AtanDown ^ 2)) * q11EdgeS005G015082F04AtanH1)) = q11EdgeS005G015082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F04AtanDown ^ 2) 0 5 q11EdgeS005G015082F04AtanH1 q11EdgeS005G015082F04AtanH0 q11EdgeS005G015082F04AtanH1_exact hBridge33
theorem q11EdgeS005G015082F04AtanP0_exact : (q11EdgeS005G015082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G015082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_33425bc76decf1d9 : q11EdgeS005G015082F04AtanP1 = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanP1_exact : (q11EdgeS005G015082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G015082F04AtanP1 = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33425bc76decf1d9
  have hBridge2 : q11EdgeS005G015082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge10 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2048562211600700045721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F04AtanP0 * (q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2048562211600700045721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2048562211600700045721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F04AtanP0 * (q11EdgeS005G015082F04AtanDown ^ 2)) = q11EdgeS005G015082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04AtanDown ^ 2) 0 q11EdgeS005G015082F04AtanP0 q11EdgeS005G015082F04AtanP1 q11EdgeS005G015082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e8fa6941e8e2cbc7 : q11EdgeS005G015082F04AtanP2 = N3.frac (4196607134798351348980866243191211490409841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanP2_exact : (q11EdgeS005G015082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G015082F04AtanP2 = N3.frac (4196607134798351348980866243191211490409841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8fa6941e8e2cbc7
  have hBridge2 : q11EdgeS005G015082F04AtanP1 = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33425bc76decf1d9
  have hBridge3 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge10 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2048562211600700045721 : Int) * (2048562211600700045721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4196607134798351348980866243191211490409841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F04AtanP1 * (q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (4196607134798351348980866243191211490409841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4196607134798351348980866243191211490409841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4196607134798351348980866243191211490409841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F04AtanP1 * (q11EdgeS005G015082F04AtanDown ^ 2)) = q11EdgeS005G015082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04AtanDown ^ 2) 1 q11EdgeS005G015082F04AtanP1 q11EdgeS005G015082F04AtanP2 q11EdgeS005G015082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b4d535479546fe44 : q11EdgeS005G015082F04AtanP3 = N3.frac (8597010793281787776369520413295280285601735422353023041728340361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanP3_exact : (q11EdgeS005G015082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G015082F04AtanP3 = N3.frac (8597010793281787776369520413295280285601735422353023041728340361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4d535479546fe44
  have hBridge2 : q11EdgeS005G015082F04AtanP2 = N3.frac (4196607134798351348980866243191211490409841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8fa6941e8e2cbc7
  have hBridge3 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge10 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4196607134798351348980866243191211490409841 : Int) * (2048562211600700045721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8597010793281787776369520413295280285601735422353023041728340361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F04AtanP2 * (q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (8597010793281787776369520413295280285601735422353023041728340361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8597010793281787776369520413295280285601735422353023041728340361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8597010793281787776369520413295280285601735422353023041728340361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F04AtanP2 * (q11EdgeS005G015082F04AtanDown ^ 2)) = q11EdgeS005G015082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04AtanDown ^ 2) 2 q11EdgeS005G015082F04AtanP2 q11EdgeS005G015082F04AtanP3 q11EdgeS005G015082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e43c70b10d96f3c6 : q11EdgeS005G015082F04AtanP4 = N3.frac (17611511443840427889780618687771603013394320266087000111101360377859478716714149645281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanP4_exact : (q11EdgeS005G015082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G015082F04AtanP4 = N3.frac (17611511443840427889780618687771603013394320266087000111101360377859478716714149645281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e43c70b10d96f3c6
  have hBridge2 : q11EdgeS005G015082F04AtanP3 = N3.frac (8597010793281787776369520413295280285601735422353023041728340361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4d535479546fe44
  have hBridge3 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge10 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8597010793281787776369520413295280285601735422353023041728340361 : Int) * (2048562211600700045721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17611511443840427889780618687771603013394320266087000111101360377859478716714149645281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F04AtanP3 * (q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (17611511443840427889780618687771603013394320266087000111101360377859478716714149645281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17611511443840427889780618687771603013394320266087000111101360377859478716714149645281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17611511443840427889780618687771603013394320266087000111101360377859478716714149645281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F04AtanP3 * (q11EdgeS005G015082F04AtanDown ^ 2)) = q11EdgeS005G015082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04AtanDown ^ 2) 3 q11EdgeS005G015082F04AtanP3 q11EdgeS005G015082F04AtanP4 q11EdgeS005G015082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b6c6946baf1ce5dd : q11EdgeS005G015082F04AtanP5 = N3.frac (36078276833024785018605908281188734926537400292888722825195226313277928425864867753565127175098932631892601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanP5_exact : (q11EdgeS005G015082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G015082F04AtanP5 = N3.frac (36078276833024785018605908281188734926537400292888722825195226313277928425864867753565127175098932631892601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6c6946baf1ce5dd
  have hBridge2 : q11EdgeS005G015082F04AtanP4 = N3.frac (17611511443840427889780618687771603013394320266087000111101360377859478716714149645281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e43c70b10d96f3c6
  have hBridge3 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge10 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17611511443840427889780618687771603013394320266087000111101360377859478716714149645281 : Int) * (2048562211600700045721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (36078276833024785018605908281188734926537400292888722825195226313277928425864867753565127175098932631892601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F04AtanP4 * (q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (36078276833024785018605908281188734926537400292888722825195226313277928425864867753565127175098932631892601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36078276833024785018605908281188734926537400292888722825195226313277928425864867753565127175098932631892601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (36078276833024785018605908281188734926537400292888722825195226313277928425864867753565127175098932631892601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F04AtanP4 * (q11EdgeS005G015082F04AtanDown ^ 2)) = q11EdgeS005G015082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04AtanDown ^ 2) 4 q11EdgeS005G015082F04AtanP4 q11EdgeS005G015082F04AtanP5 q11EdgeS005G015082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_94b4e0e0a0a38a2c : q11EdgeS005G015082F04AtanP6 = N3.frac (73908594579803553958647879049577969469591184912793335539902833915234080450726476947263171676851044030963064223776995283461610321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanP6_exact : (q11EdgeS005G015082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G015082F04AtanP6 = N3.frac (73908594579803553958647879049577969469591184912793335539902833915234080450726476947263171676851044030963064223776995283461610321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94b4e0e0a0a38a2c
  have hBridge2 : q11EdgeS005G015082F04AtanP5 = N3.frac (36078276833024785018605908281188734926537400292888722825195226313277928425864867753565127175098932631892601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6c6946baf1ce5dd
  have hBridge3 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45261045189 : Int) * (-45261045189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2048562211600700045721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F04AtanDown ^ 2) = (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanDown) := pow_two q11EdgeS005G015082F04AtanDown
  have hBridge10 : (q11EdgeS005G015082F04AtanDown ^ 2) = N3.frac (2048562211600700045721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36078276833024785018605908281188734926537400292888722825195226313277928425864867753565127175098932631892601 : Int) * (2048562211600700045721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (73908594579803553958647879049577969469591184912793335539902833915234080450726476947263171676851044030963064223776995283461610321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F04AtanP5 * (q11EdgeS005G015082F04AtanDown ^ 2)) = N3.frac (73908594579803553958647879049577969469591184912793335539902833915234080450726476947263171676851044030963064223776995283461610321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73908594579803553958647879049577969469591184912793335539902833915234080450726476947263171676851044030963064223776995283461610321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (73908594579803553958647879049577969469591184912793335539902833915234080450726476947263171676851044030963064223776995283461610321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F04AtanP5 * (q11EdgeS005G015082F04AtanDown ^ 2)) = q11EdgeS005G015082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F04AtanDown ^ 2) 5 q11EdgeS005G015082F04AtanP5 q11EdgeS005G015082F04AtanP6 q11EdgeS005G015082F04AtanP5_exact hBridge19
def q11EdgeS005G015082F04AtanSeries : QI := ⟨((-706775441651217252577160482899256298869037200007658116967967924906426498944494139129789888987817478654719852063784823807811520022149939768996118245221508403669 : Rat) / (5005 * 2 ^ 520)), ((-706775441635592898507040157649575180435748054575881150656567428392000896612591107126936898748357074647476283729236483004967946807402782977506507381436383407659 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G015082F04AtanShifted : QI := ⟨((333953024317777214755218728540231961331439009265651342627542114665781106495024194254876587956635657308210261666978363489245941900498967641397754127592557396641400037385521211 : Rat) / (477313995361328125 * 2 ^ 520)), ((333953024319267269277206513644853354540588709328515583213234903761816381563872071911439072113469846966195660849875828322553679370483167020933944772211898941583486544381392837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G015082F04AtanPositive : QI := ⟨((2239532862176343500719790000562413140673792714441698478774296465868474413345539222822850477630962080976768430927663404389694011236153732468744252114300872629914837870301497403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2239532862177833555249969445663294628912650421720873786238411401684732458050069037128073536613298968708349213516606444376271842633167150925981008943426292370972879017589782469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G015082F04AtanValue : QI := ⟨((1502987443249 : Rat) / 1099511627776), ((1502987443251 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_134cb12611bdf8fa : q11EdgeS005G015082F04AtanSeries.lo = N3.frac (-706775441651217252577160482899256298869037200007658116967967924906426498944494139129789888987817478654719852063784823807811520022149939768996118245221508403669) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c654eef444e1f40 : q11EdgeS005G015082F04AtanSeries.hi = N3.frac (-706775441635592898507040157649575180435748054575881150656567428392000896612591107126936898748357074647476283729236483004967946807402782977506507381436383407659) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanSeries_exact : atser q11EdgeS005G015082F04AtanRatio = q11EdgeS005G015082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082F04AtanRatio q11EdgeS005G015082F04AtanDown q11EdgeS005G015082F04AtanUp q11EdgeS005G015082F04AtanH0 q11EdgeS005G015082F04AtanP6 q11EdgeS005G015082F04AtanSeries
    q11EdgeS005G015082F04AtanDown_exact q11EdgeS005G015082F04AtanUp_exact q11EdgeS005G015082F04AtanH0_exact q11EdgeS005G015082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F04AtanDown = N3.frac (-45261045189) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082F04AtanUp = N3.frac (-11315261297) (274877906944) := by simp only [q11EdgeS005G015082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082F04AtanH0 = N3.frac (993605224844867263763862595348116794396460178286486830316128012617331724040774381386227421870179384440580413301163776334197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06b5f3e9cabc6a76
  have hBridge7 : q11EdgeS005G015082F04AtanP6 = N3.frac (73908594579803553958647879049577969469591184912793335539902833915234080450726476947263171676851044030963064223776995283461610321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94b4e0e0a0a38a2c
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-45261045189 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-45261045189 : Int) * (993605224844867263763862595348116794396460178286486830316128012617331724040774381386227421870179384440580413301163776334197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-44971610981730042739922967153237935417228006111063677014991645134581813326412766954475559803497156010701313571812270346951979183028233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanH0) = N3.frac (-44971610981730042739922967153237935417228006111063677014991645134581813326412766954475559803497156010701313571812270346951979183028233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G015082F04AtanDown) = N3.frac (45261045189) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-45261045189) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (45261045189 : Int) * (73908594579803553958647879049577969469591184912793335539902833915234080450726476947263171676851044030963064223776995283461610321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3345180239131969122465161491001954847542028981693994184089581878506571510793192560988845183141420009107247965022279791783395809085489795669 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G015082F04AtanDown) * q11EdgeS005G015082F04AtanP6) = N3.frac (3345180239131969122465161491001954847542028981693994184089581878506571510793192560988845183141420009107247965022279791783395809085489795669) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3345180239131969122465161491001954847542028981693994184089581878506571510793192560988845183141420009107247965022279791783395809085489795669 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3345180239131969122465161491001954847542028981693994184089581878506571510793192560988845183141420009107247965022279791783395809085489795669 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G015082F04AtanDown) * q11EdgeS005G015082F04AtanP6) / (13 : Rat)) = N3.frac (3345180239131969122465161491001954847542028981693994184089581878506571510793192560988845183141420009107247965022279791783395809085489795669) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-44971610981730042739922967153237935417228006111063677014991645134581813326412766954475559803497156010701313571812270346951979183028233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3345180239131969122465161491001954847542028981693994184089581878506571510793192560988845183141420009107247965022279791783395809085489795669 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-706775441651217252577160482899256298869037200007658116967967924906426498944494139129789888987817478654719852063784823807811520022149939768996118245221508403669 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanH0) - (((-q11EdgeS005G015082F04AtanDown) * q11EdgeS005G015082F04AtanP6) / (13 : Rat))) = N3.frac (-706775441651217252577160482899256298869037200007658116967967924906426498944494139129789888987817478654719852063784823807811520022149939768996118245221508403669) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-44971610981730042739922967153237935417228006111063677014991645134581813326412766954475559803497156010701313571812270346951979183028233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3345180239131969122465161491001954847542028981693994184089581878506571510793192560988845183141420009107247965022279791783395809085489795669 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-706775441651217250001371698767640074570862851936152884360605609002050977195516092679729825677059206693309061044891416795230586954994500095781345249394365738539 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanH0) + (((-q11EdgeS005G015082F04AtanDown) * q11EdgeS005G015082F04AtanP6) / (13 : Rat))) = N3.frac (-706775441651217250001371698767640074570862851936152884360605609002050977195516092679729825677059206693309061044891416795230586954994500095781345249394365738539) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-11315261297 : Int) * 1099511627776 - (-45261045189 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G015082F04AtanUp - q11EdgeS005G015082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-706775441651217250001371698767640074570862851936152884360605609002050977195516092679729825677059206693309061044891416795230586954994500095781345249394365738539 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-706775441635592898507040157649575180435748054575881150656567428392000896612591107126936898748357074647476283729236483004967946807402782977506507381436383407659 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanH0) + (((-q11EdgeS005G015082F04AtanDown) * q11EdgeS005G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G015082F04AtanUp - q11EdgeS005G015082F04AtanDown)) = N3.frac (-706775441635592898507040157649575180435748054575881150656567428392000896612591107126936898748357074647476283729236483004967946807402782977506507381436383407659) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G015082F04AtanSeries.lo = N3.frac (-706775441651217252577160482899256298869037200007658116967967924906426498944494139129789888987817478654719852063784823807811520022149939768996118245221508403669) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_134cb12611bdf8fa
  have hBridge53 : q11EdgeS005G015082F04AtanSeries.hi = N3.frac (-706775441635592898507040157649575180435748054575881150656567428392000896612591107126936898748357074647476283729236483004967946807402782977506507381436383407659) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c654eef444e1f40
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-706775441651217252577160482899256298869037200007658116967967924906426498944494139129789888987817478654719852063784823807811520022149939768996118245221508403669 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-706775441651217252577160482899256298869037200007658116967967924906426498944494139129789888987817478654719852063784823807811520022149939768996118245221508403669 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanH0) - (((-q11EdgeS005G015082F04AtanDown) * q11EdgeS005G015082F04AtanP6) / (13 : Rat))) = q11EdgeS005G015082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-706775441635592898507040157649575180435748054575881150656567428392000896612591107126936898748357074647476283729236483004967946807402782977506507381436383407659 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-706775441635592898507040157649575180435748054575881150656567428392000896612591107126936898748357074647476283729236483004967946807402782977506507381436383407659 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G015082F04AtanDown * q11EdgeS005G015082F04AtanH0) + (((-q11EdgeS005G015082F04AtanDown) * q11EdgeS005G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G015082F04AtanUp - q11EdgeS005G015082F04AtanDown)) = q11EdgeS005G015082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f4a7a319a75ff407 : q11EdgeS005G015082F04AtanShifted.lo = N3.frac (333953024317777214755218728540231961331439009265651342627542114665781106495024194254876587956635657308210261666978363489245941900498967641397754127592557396641400037385521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2c8e3cb59199a43 : q11EdgeS005G015082F04AtanShifted.hi = N3.frac (333953024319267269277206513644853354540588709328515583213234903761816381563872071911439072113469846966195660849875828322553679370483167020933944772211898941583486544381392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanShifted_exact : atanS q11EdgeS005G015082F04AtanReduced = q11EdgeS005G015082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082F04AtanReduced q11EdgeS005G015082F04AtanRatio q11EdgeS005G015082F04AtanIndex q11EdgeS005G015082F04AtanSeries q11EdgeS005G015082F04AtanShifted
    q11EdgeS005G015082F04AtanIndex_exact q11EdgeS005G015082F04AtanRatio_exact q11EdgeS005G015082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082F04AtanSeries.lo = N3.frac (-706775441651217252577160482899256298869037200007658116967967924906426498944494139129789888987817478654719852063784823807811520022149939768996118245221508403669) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_134cb12611bdf8fa
  have hBridge9 : q11EdgeS005G015082F04AtanSeries.hi = N3.frac (-706775441635592898507040157649575180435748054575881150656567428392000896612591107126936898748357074647476283729236483004967946807402782977506507381436383407659) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c654eef444e1f40
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-706775441651217252577160482899256298869037200007658116967967924906426498944494139129789888987817478654719852063784823807811520022149939768996118245221508403669 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (333953024317777214755218728540231961331439009265651342627542114665781106495024194254876587956635657308210261666978363489245941900498967641397754127592557396641400037385521211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G015082F04AtanSeries.lo) = N3.frac (333953024317777214755218728540231961331439009265651342627542114665781106495024194254876587956635657308210261666978363489245941900498967641397754127592557396641400037385521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-706775441635592898507040157649575180435748054575881150656567428392000896612591107126936898748357074647476283729236483004967946807402782977506507381436383407659 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (333953024319267269277206513644853354540588709328515583213234903761816381563872071911439072113469846966195660849875828322553679370483167020933944772211898941583486544381392837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G015082F04AtanSeries.hi) = N3.frac (333953024319267269277206513644853354540588709328515583213234903761816381563872071911439072113469846966195660849875828322553679370483167020933944772211898941583486544381392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082F04AtanShifted.lo = N3.frac (333953024317777214755218728540231961331439009265651342627542114665781106495024194254876587956635657308210261666978363489245941900498967641397754127592557396641400037385521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4a7a319a75ff407
  have hBridge21 : q11EdgeS005G015082F04AtanShifted.hi = N3.frac (333953024319267269277206513644853354540588709328515583213234903761816381563872071911439072113469846966195660849875828322553679370483167020933944772211898941583486544381392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2c8e3cb59199a43
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (333953024317777214755218728540231961331439009265651342627542114665781106495024194254876587956635657308210261666978363489245941900498967641397754127592557396641400037385521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (333953024317777214755218728540231961331439009265651342627542114665781106495024194254876587956635657308210261666978363489245941900498967641397754127592557396641400037385521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G015082F04AtanSeries.lo) = q11EdgeS005G015082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (333953024319267269277206513644853354540588709328515583213234903761816381563872071911439072113469846966195660849875828322553679370483167020933944772211898941583486544381392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (333953024319267269277206513644853354540588709328515583213234903761816381563872071911439072113469846966195660849875828322553679370483167020933944772211898941583486544381392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G015082F04AtanSeries.hi) = q11EdgeS005G015082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cc516c9b6e8b0f13 : q11EdgeS005G015082F04AtanPositive.lo = N3.frac (2239532862176343500719790000562413140673792714441698478774296465868474413345539222822850477630962080976768430927663404389694011236153732468744252114300872629914837870301497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10b8ede6f2c591a2 : q11EdgeS005G015082F04AtanPositive.hi = N3.frac (2239532862177833555249969445663294628912650421720873786238411401684732458050069037128073536613298968708349213516606444376271842633167150925981008943426292370972879017589782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F04AtanPositive_exact : atanP q11EdgeS005G015082F04AtanMagnitude = q11EdgeS005G015082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082F04AtanMagnitude q11EdgeS005G015082F04AtanReduced q11EdgeS005G015082F04AtanShifted q11EdgeS005G015082F04AtanPositive
    q11EdgeS005G015082F04AtanReduced_exact q11EdgeS005G015082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F04AtanMagnitude = N3.frac (2018437002295760029) (417227179750000000) := by simp only [q11EdgeS005G015082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 417227179750000000 < (2018437002295760029 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G015082F04AtanShifted.lo = N3.frac (333953024317777214755218728540231961331439009265651342627542114665781106495024194254876587956635657308210261666978363489245941900498967641397754127592557396641400037385521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4a7a319a75ff407
  have hBridge24 : q11EdgeS005G015082F04AtanShifted.hi = N3.frac (333953024319267269277206513644853354540588709328515583213234903761816381563872071911439072113469846966195660849875828322553679370483167020933944772211898941583486544381392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2c8e3cb59199a43
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (333953024319267269277206513644853354540588709328515583213234903761816381563872071911439072113469846966195660849875828322553679370483167020933944772211898941583486544381392837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2239532862176343500719790000562413140673792714441698478774296465868474413345539222822850477630962080976768430927663404389694011236153732468744252114300872629914837870301497403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082F04AtanShifted.hi) = N3.frac (2239532862176343500719790000562413140673792714441698478774296465868474413345539222822850477630962080976768430927663404389694011236153732468744252114300872629914837870301497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (333953024317777214755218728540231961331439009265651342627542114665781106495024194254876587956635657308210261666978363489245941900498967641397754127592557396641400037385521211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2239532862177833555249969445663294628912650421720873786238411401684732458050069037128073536613298968708349213516606444376271842633167150925981008943426292370972879017589782469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082F04AtanShifted.lo) = N3.frac (2239532862177833555249969445663294628912650421720873786238411401684732458050069037128073536613298968708349213516606444376271842633167150925981008943426292370972879017589782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G015082F04AtanPositive.lo = N3.frac (2239532862176343500719790000562413140673792714441698478774296465868474413345539222822850477630962080976768430927663404389694011236153732468744252114300872629914837870301497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc516c9b6e8b0f13
  have hBridge46 : q11EdgeS005G015082F04AtanPositive.hi = N3.frac (2239532862177833555249969445663294628912650421720873786238411401684732458050069037128073536613298968708349213516606444376271842633167150925981008943426292370972879017589782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10b8ede6f2c591a2
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2239532862176343500719790000562413140673792714441698478774296465868474413345539222822850477630962080976768430927663404389694011236153732468744252114300872629914837870301497403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2239532862176343500719790000562413140673792714441698478774296465868474413345539222822850477630962080976768430927663404389694011236153732468744252114300872629914837870301497403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082F04AtanShifted.hi) = q11EdgeS005G015082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2239532862177833555249969445663294628912650421720873786238411401684732458050069037128073536613298968708349213516606444376271842633167150925981008943426292370972879017589782469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2239532862177833555249969445663294628912650421720873786238411401684732458050069037128073536613298968708349213516606444376271842633167150925981008943426292370972879017589782469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082F04AtanShifted.lo) = q11EdgeS005G015082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G015082F04AtanValue_exact : atanI q11EdgeS005G015082F04AtanArgument = q11EdgeS005G015082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082F04AtanArgument q11EdgeS005G015082F04AtanMagnitude q11EdgeS005G015082F04AtanPositive q11EdgeS005G015082F04AtanValue
    q11EdgeS005G015082F04AtanMagnitude_exact q11EdgeS005G015082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F04AtanArgument = N3.frac (2018437002295760029) (417227179750000000) := by simp only [q11EdgeS005G015082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 417227179750000000 ≤ (2018437002295760029 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G015082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082F04AtanPositive.lo = N3.frac (2239532862176343500719790000562413140673792714441698478774296465868474413345539222822850477630962080976768430927663404389694011236153732468744252114300872629914837870301497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc516c9b6e8b0f13
  have hBridge10 : q11EdgeS005G015082F04AtanPositive.hi = N3.frac (2239532862177833555249969445663294628912650421720873786238411401684732458050069037128073536613298968708349213516606444376271842633167150925981008943426292370972879017589782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10b8ede6f2c591a2
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1502987443249 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2239532862176343500719790000562413140673792714441698478774296465868474413345539222822850477630962080976768430927663404389694011236153732468744252114300872629914837870301497403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 541078294812438162024408372224335614287145757888659667620536257569589077541709871814152035079026945539020326684638202722691152010082254848291290085936107030328577462766665728 rfl
  have hInt13 : (2239532862176343500719790000562413140673792714441698478774296465868474413345539222822850477630962080976768430927663404389694011236153732468744252114300872629914837870301497403 : Int) * 1099511627776 < ((1502987443249 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1097253704439580843917193071037877761397283586155894259515851072162525887558829742904924646130088085114998458721205612817422084891133384374899637972546580969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G015082F04AtanPositive.lo) = N3.frac (1502987443249) 1099511627776 := root129_rdn_cert (1502987443249 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1502987443251 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2239532862177833555249969445663294628912650421720873786238411401684732458050069037128073536613298968708349213516606444376271842633167150925981008943426292370972879017589782469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 541078577513023756329440594933959463972082790578401526971794906170027199899986337534364816030062340893722936266842978228881747939495763835874907977424661379257458715938258943 rfl
  have hInt17 : (2239532862177833555249969445663294628912650421720873786238411401684732458050069037128073536613298968708349213516606444376271842633167150925981008943426292370972879017589782469 : Int) * 1099511627776 ≤ (1502987443251 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1097253421738995249612160848328253911712346553466152400164592423562087765200553277184711865179052689760295849139000837311231488961719875387316020081058026620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G015082F04AtanPositive.hi) = N3.frac (1502987443251) 1099511627776 := root129_rup_cert (1502987443251 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G015082F04AtanValue.lo = N3.frac (1502987443249) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G015082F04AtanValue.hi = N3.frac (1502987443251) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1502987443249 : Int) * 1099511627776 = (1502987443249 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G015082F04AtanPositive.lo) = q11EdgeS005G015082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1502987443251 : Int) * 1099511627776 = (1502987443251 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G015082F04AtanPositive.hi) = q11EdgeS005G015082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G015082F04 : EV := ⟨⟨((5375347332001 : Rat) / 1099511627776), ((5375347332011 : Rat) / 1099511627776)⟩, ⟨((3657888233239 : Rat) / 2199023255552), ((1828944116621 : Rat) / 1099511627776)⟩, ⟨((1502987443249 : Rat) / 1099511627776), ((1502987443251 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G015082F04AtU_exact : edge q11EdgeS005G015082F04U q11EdgeS005G015082Y = q11EdgeS005G015082F04 := by
  refine q11Edge082_exact q11EdgeS005G015082F04U q11EdgeS005G015082Y q11EdgeS005G015082F04LogArgument q11EdgeS005G015082F04AtanArgument q11EdgeS005G015082F04LogValue q11EdgeS005G015082F04AtanValue q11EdgeS005G015082F04
    q11EdgeS005G015082F04LogArgument_exact q11EdgeS005G015082F04AtanArgument_exact q11EdgeS005G015082F04LogValue_exact q11EdgeS005G015082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F04U = N3.frac (2018437002295760029) (390560945858605000) := by simp only [q11EdgeS005G015082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 390560945858605000 ≤ (2018437002295760029 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G015082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082F04LogValue.lo = N3.frac (3657888233239) (1099511627776) := by simp only [q11EdgeS005G015082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082F04LogValue.hi = N3.frac (1828944116621) (549755813888) := by simp only [q11EdgeS005G015082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3657888233239 : Int) * (2199023255552 : Int) = (3657888233239 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.lo) = N3.frac (3657888233239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1828944116621 : Int) * (1099511627776 : Int) = (1828944116621 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.hi) = N3.frac (1828944116621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082F04AtanValue.lo = N3.frac (1502987443249) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082F04AtanValue.hi = N3.frac (1502987443251) (1099511627776) := by simp only [q11EdgeS005G015082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3657888233239 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1458864977687 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.lo) - (1 : Rat)) = N3.frac (1458864977687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2018437002295760029 : Int) * (1458864977687 : Int) * (858852602653457978973224960000 : Int) = (2944627052316819122481791472923 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.lo) - (1 : Rat))) = N3.frac (2944627052316819122481791472923) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (1502987443249 : Int) * (5367828766584112368582656 : Int) = (7838590151830543087596875 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082F04AtanValue.lo) = N3.frac (7838590151830543087596875) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2944627052316819122481791472923 : Int) * 5367828766584112368582656 + (7838590151830543087596875 : Int) * 858852602653457978973224960000) * (858852602653457978973224960000 : Int) = (4198801476609706016497291472923 : Int) * 858852602653457978973224960000 * 5367828766584112368582656 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F04AtanValue.lo)) = N3.frac (4198801476609706016497291472923) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1828944116621 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (729432488845 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.hi) - (1 : Rat)) = N3.frac (729432488845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (85885260265345797897322496000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2018437002295760029 : Int) * (729432488845 : Int) * (85885260265345797897322496000 : Int) = (294462705232287443348867875301 : Int) * 390560945858605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.hi) - (1 : Rat))) = N3.frac (294462705232287443348867875301) (85885260265345797897322496000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (1502987443251 : Int) * (5367828766584112368582656 : Int) = (7838590151840973767090625 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082F04AtanValue.hi) = N3.frac (7838590151840973767090625) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85885260265345797897322496000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (85885260265345797897322496000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((294462705232287443348867875301 : Int) * 5367828766584112368582656 + (7838590151840973767090625 : Int) * 85885260265345797897322496000) * (85885260265345797897322496000 : Int) = (419880147661743023622317875301 : Int) * 85885260265345797897322496000 * 5367828766584112368582656 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F04AtanValue.hi)) = N3.frac (419880147661743023622317875301) (85885260265345797897322496000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (858852602653457978973224960000 : Nat) := by decide +kernel
  have hInt79 : (5375347332001 : Int) * 858852602653457978973224960000 ≤ (4198801476609706016497291472923 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (4198801476609706016497291472923 : Int) * 1099511627776 < ((5375347332001 : Int)+1) * 858852602653457978973224960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F04AtanValue.lo))) = N3.frac (5375347332001) 1099511627776 := root129_rdn_cert (5375347332001 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85885260265345797897322496000 : Nat) := by decide +kernel
  have hInt83 : ((5375347332011 : Int)-1) * 85885260265345797897322496000 < (419880147661743023622317875301 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (419880147661743023622317875301 : Int) * 1099511627776 ≤ (5375347332011 : Int) * 85885260265345797897322496000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F04AtanValue.hi))) = N3.frac (5375347332011) 1099511627776 := root129_rup_cert (5375347332011 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082F04.g.lo = N3.frac (5375347332001) (1099511627776) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5375347332001 : Int) * 1099511627776 = (5375347332001 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F04AtanValue.lo))) = q11EdgeS005G015082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082F04.g.hi = N3.frac (5375347332011) (1099511627776) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5375347332011 : Int) * 1099511627776 = (5375347332011 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F04AtanValue.hi))) = q11EdgeS005G015082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082F04.l.lo = N3.frac (3657888233239) (2199023255552) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3657888233239 : Int) * 2199023255552 = (3657888233239 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.lo) = q11EdgeS005G015082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082F04.l.hi = N3.frac (1828944116621) (1099511627776) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1828944116621 : Int) * 1099511627776 = (1828944116621 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F04LogValue.hi) = q11EdgeS005G015082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082F04.a.lo = N3.frac (1502987443249) (1099511627776) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1502987443249 : Int) * 1099511627776 = (1502987443249 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082F04AtanValue.lo = q11EdgeS005G015082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082F04.a.hi = N3.frac (1502987443251) (1099511627776) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1502987443251 : Int) * 1099511627776 = (1502987443251 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082F04AtanValue.hi = q11EdgeS005G015082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082F04_exact : edge (q11EdgeS005G015082X + frequencyEdge 4) q11EdgeS005G015082Y = q11EdgeS005G015082F04 := by
  rw [q11EdgeS005G015082F04U_exact]
  exact q11EdgeS005G015082F04AtU_exact

end Li2Lean.P0.Q11Data
end
