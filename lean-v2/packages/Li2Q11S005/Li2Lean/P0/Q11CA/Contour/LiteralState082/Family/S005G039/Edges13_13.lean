/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G039.Coordinates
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

def q11EdgeS005G039082F04U : Rat := ((144437418434804003850562901 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082F04LogArgument : Rat := ((20863038301576235790918315309562054039642654557535801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082F04AtanArgument : Rat := ((144437418434804003850562901 : Rat) / 932983100370150000000000)
theorem q11EdgeS005G039082F04U_exact : q11EdgeS005G039082X + frequencyEdge 4 = q11EdgeS005G039082F04U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 2 + (9 : Int) * 33202592173158307014245000) * (33202592173158307014245000 : Int) = (144437418434804003850562901 : Int) * 33202592173158307014245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X + frequencyEdge 4) = N3.frac (144437418434804003850562901) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082F04U = N3.frac (144437418434804003850562901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (144437418434804003850562901 : Int) * 33202592173158307014245000 = (144437418434804003850562901 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X + frequencyEdge 4) = q11EdgeS005G039082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082F04LogArgument_exact : q11EdgeS005G039082F04U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082F04LogArgument := by
  have hBridge1 : q11EdgeS005G039082F04U = N3.frac (144437418434804003850562901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (144437418434804003850562901 : Int) * (144437418434804003850562901 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (20862167844110659493529248298539554039642654557535801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F04U * q11EdgeS005G039082F04U) = N3.frac (20862167844110659493529248298539554039642654557535801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04U ^ 2) = (q11EdgeS005G039082F04U * q11EdgeS005G039082F04U) := pow_two q11EdgeS005G039082F04U
  have hBridge8 : (q11EdgeS005G039082F04U ^ 2) = N3.frac (20862167844110659493529248298539554039642654557535801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (186596620074030000000 : Int) * (186596620074030000000 : Int) * (44096485080682930735729165364781166665316801 : Int) = (34818298623051895562680440900000000000000 : Int) * 6640518434631661402849 * 6640518434631661402849 := by decide +kernel
  have hBridge14 : (q11EdgeS005G039082Y * q11EdgeS005G039082Y) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G039082Y ^ 2) = (q11EdgeS005G039082Y * q11EdgeS005G039082Y) := pow_two q11EdgeS005G039082Y
  have hBridge16 : (q11EdgeS005G039082Y ^ 2) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := hBridge15.trans hBridge14
  have hInt17 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((20862167844110659493529248298539554039642654557535801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (20863038301576235790918315309562054039642654557535801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082F04U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (20863038301576235790918315309562054039642654557535801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082F04LogArgument = N3.frac (20863038301576235790918315309562054039642654557535801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20863038301576235790918315309562054039642654557535801 : Int) * 1102412127017073268393229134119529166632920025000000 = (20863038301576235790918315309562054039642654557535801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082F04U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082F04AtanArgument_exact : q11EdgeS005G039082F04U / q11EdgeS005G039082Y = q11EdgeS005G039082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G039082F04U = N3.frac (144437418434804003850562901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (144437418434804003850562901 : Int) * 6640518434631661402849 * (932983100370150000000000 : Int) = (144437418434804003850562901 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F04U / q11EdgeS005G039082Y) = N3.frac (144437418434804003850562901) (932983100370150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082F04AtanArgument = N3.frac (144437418434804003850562901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (144437418434804003850562901 : Int) * 932983100370150000000000 = (144437418434804003850562901 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082F04U / q11EdgeS005G039082Y) = q11EdgeS005G039082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082F04LogK : Int := 4
def q11EdgeS005G039082F04LogDown : Rat := ((20320455709 : Rat) / 17179869184)
def q11EdgeS005G039082F04LogUp : Rat := ((1300509165377 : Rat) / 1099511627776)
def q11EdgeS005G039082F04LogY : Rat := ((3140586525 : Rat) / 37500324893)
theorem q11EdgeS005G039082F04LogK_exact : logRed q11EdgeS005G039082F04LogArgument = q11EdgeS005G039082F04LogK := by
  have hBridge1 : q11EdgeS005G039082F04LogArgument = N3.frac (20863038301576235790918315309562054039642654557535801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-164398695143685933142780565157213195752976187895799 : Int) * 20863038301576235790918315309562054039642654557535801 + (3111228722412952819943296370871428177858316871228672 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082F04LogArgument.num = (20863038301576235790918315309562054039642654557535801 : Int) ∧ q11EdgeS005G039082F04LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (-164398695143685933142780565157213195752976187895799) (3111228722412952819943296370871428177858316871228672) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 173 ≤ 20863038301576235790918315309562054039642654557535801 := by decide +kernel
  have hInt6 : (20863038301576235790918315309562054039642654557535801 : Nat) < 2 ^ (173 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 20863038301576235790918315309562054039642654557535801 = 173 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 169 ≤ 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hInt9 : (1102412127017073268393229134119529166632920025000000 : Nat) < 2 ^ (169 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1102412127017073268393229134119529166632920025000000 = 169 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17638594032273172294291666145912466666126720400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20863038301576235790918315309562054039642654557535801 : Int) * 1 * (17638594032273172294291666145912466666126720400000000 : Int) = (20863038301576235790918315309562054039642654557535801 : Int) * 1102412127017073268393229134119529166632920025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F04LogArgument / pow2z (4 : Int)) = N3.frac (20863038301576235790918315309562054039642654557535801) (17638594032273172294291666145912466666126720400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (17638594032273172294291666145912466666126720400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (20863038301576235790918315309562054039642654557535801 : Int) * 3 ≤ (4 : Int) * 17638594032273172294291666145912466666126720400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G039082F04LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (17638594032273172294291666145912466666126720400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 17638594032273172294291666145912466666126720400000000 ≤ (20863038301576235790918315309562054039642654557535801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (173 : Int) - 169 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 20863038301576235790918315309562054039642654557535801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G039082F04LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G039082F04LogDown_exact : rdn (q11EdgeS005G039082F04LogArgument / pow2z q11EdgeS005G039082F04LogK) = q11EdgeS005G039082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G039082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F04LogArgument = N3.frac (20863038301576235790918315309562054039642654557535801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17638594032273172294291666145912466666126720400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20863038301576235790918315309562054039642654557535801 : Int) * 1 * (17638594032273172294291666145912466666126720400000000 : Int) = (20863038301576235790918315309562054039642654557535801 : Int) * 1102412127017073268393229134119529166632920025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F04LogArgument / pow2z q11EdgeS005G039082F04LogK) = N3.frac (20863038301576235790918315309562054039642654557535801) (17638594032273172294291666145912466666126720400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17638594032273172294291666145912466666126720400000000 : Nat) := by decide +kernel
  have hInt17 : (1300509165376 : Int) * 17638594032273172294291666145912466666126720400000000 ≤ (20863038301576235790918315309562054039642654557535801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (20863038301576235790918315309562054039642654557535801 : Int) * 1099511627776 < ((1300509165376 : Int)+1) * 17638594032273172294291666145912466666126720400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G039082F04LogArgument / pow2z q11EdgeS005G039082F04LogK)) = N3.frac (1300509165376) 1099511627776 := root129_rdn_cert (1300509165376 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082F04LogDown = N3.frac (20320455709) (17179869184) := by simp only [q11EdgeS005G039082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1300509165376 : Int) * 17179869184 = (20320455709 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G039082F04LogArgument / pow2z q11EdgeS005G039082F04LogK)) = q11EdgeS005G039082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082F04LogUp_exact : rup (q11EdgeS005G039082F04LogArgument / pow2z q11EdgeS005G039082F04LogK) = q11EdgeS005G039082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G039082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F04LogArgument = N3.frac (20863038301576235790918315309562054039642654557535801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17638594032273172294291666145912466666126720400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20863038301576235790918315309562054039642654557535801 : Int) * 1 * (17638594032273172294291666145912466666126720400000000 : Int) = (20863038301576235790918315309562054039642654557535801 : Int) * 1102412127017073268393229134119529166632920025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F04LogArgument / pow2z q11EdgeS005G039082F04LogK) = N3.frac (20863038301576235790918315309562054039642654557535801) (17638594032273172294291666145912466666126720400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17638594032273172294291666145912466666126720400000000 : Nat) := by decide +kernel
  have hInt17 : ((1300509165377 : Int)-1) * 17638594032273172294291666145912466666126720400000000 < (20863038301576235790918315309562054039642654557535801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (20863038301576235790918315309562054039642654557535801 : Int) * 1099511627776 ≤ (1300509165377 : Int) * 17638594032273172294291666145912466666126720400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G039082F04LogArgument / pow2z q11EdgeS005G039082F04LogK)) = N3.frac (1300509165377) 1099511627776 := root129_rup_cert (1300509165377 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082F04LogUp = N3.frac (1300509165377) (1099511627776) := by simp only [q11EdgeS005G039082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1300509165377 : Int) * 1099511627776 = (1300509165377 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G039082F04LogArgument / pow2z q11EdgeS005G039082F04LogK)) = q11EdgeS005G039082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082F04LogY_exact : logCoordinate q11EdgeS005G039082F04LogDown = q11EdgeS005G039082F04LogY := by
  have hBridge1 : q11EdgeS005G039082F04LogDown = N3.frac (20320455709) (17179869184) := by simp only [q11EdgeS005G039082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((20320455709 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (3140586525 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082F04LogDown - (1 : Rat)) = N3.frac (3140586525) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((20320455709 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (37500324893 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082F04LogDown + (1 : Rat)) = N3.frac (37500324893) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3140586525 : Int) * 17179869184 * (37500324893 : Int) = (3140586525 : Int) * 17179869184 * (37500324893 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082F04LogDown - (1 : Rat)) / (q11EdgeS005G039082F04LogDown + (1 : Rat))) = N3.frac (3140586525) (37500324893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082F04LogDown = ((q11EdgeS005G039082F04LogDown - (1 : Rat)) / (q11EdgeS005G039082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082F04LogDown = N3.frac (3140586525) (37500324893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3140586525 : Int) * 37500324893 = (3140586525 : Int) * 37500324893 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082F04LogDown = q11EdgeS005G039082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082F04LogH0 : Rat := ((424482191792131589346247213783071880811243099851938561197499511471286154296987882299657260349455503018007548 : Rat) / 423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173)
def q11EdgeS005G039082F04LogH1 : Rat := ((302415415669838875215345321180875502829411249602555436764524821436063914104948387806477 : Rat) / 903425246218158266201911778882605557727970760533229145106311263774471770967323405935431)
def q11EdgeS005G039082F04LogH2 : Rat := ((215220232679629260518288356206239593338765506229322963505399889248 : Rat) / 1070707664836984896598011030302059304627651150061438005522330211865)
def q11EdgeS005G039082F04LogH3 : Rat := ((21873034229652070828367425497195008851483111 : Rat) / 152275784854101897459367815221015122038829277)
def q11EdgeS005G039082F04LogH4 : Rat := ((15557787591375214256564 : Rat) / 139221162340974990683451)
def q11EdgeS005G039082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082F04LogP1 : Rat := ((9863283721011575625 : Rat) / 1406274367080555461449)
def q11EdgeS005G039082F04LogP2 : Rat := ((97284365761171953188245935245094140625 : Rat) / 1977607595507816850121659937935261325179601)
def q11EdgeS005G039082F04LogP3 : Rat := ((959543301121103227099814347737981871693218758486572265625 : Rat) / 2781058869706454276877950728057296895136756233925813001356701849)
def q11EdgeS005G039082F04LogP4 : Rat := ((9464247821553485822839204868709467056923869763075957640020356518707275390625 : Rat) / 3910931801810208944597020687803487262891648313996662965828187289066977363494906519201)
def q11EdgeS005G039082F04LogP5 : Rat := ((93348561469947764230903589451454031772001339995072024247224566691738461964042339420318603515625 : Rat) / 5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249)
def q11EdgeS005G039082F04LogP6 : Rat := ((920723346726384181600883023045319224719241587940110889991447803682579575954327548792957576294369757175445556640625 : Rat) / 7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801)
theorem q11EdgeS005G039082F04LogH6_exact : hsum (q11EdgeS005G039082F04LogY ^ 2) 6 0 = q11EdgeS005G039082F04LogH6 := by
  have hBridge1 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge8 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082F04LogH5_exact : hsum (q11EdgeS005G039082F04LogY ^ 2) 5 1 = q11EdgeS005G039082F04LogH5 := by
  have hBridge1 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge8 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9863283721011575625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1406274367080555461449 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH6)) = q11EdgeS005G039082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 5 0 q11EdgeS005G039082F04LogH6 q11EdgeS005G039082F04LogH5 q11EdgeS005G039082F04LogH6_exact hBridge32
theorem q11EdgeS005G039082F04LogH4_exact : hsum (q11EdgeS005G039082F04LogY ^ 2) 4 2 = q11EdgeS005G039082F04LogH4 := by
  have hBridge1 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge8 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F04LogH4 = N3.frac (15557787591375214256564) (139221162340974990683451) := by simp only [q11EdgeS005G039082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15469018037886110075939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9863283721011575625 : Int) * (1 : Int) * (15469018037886110075939 : Int) = (9863283721011575625 : Int) * 1406274367080555461449 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH5) = N3.frac (9863283721011575625) (15469018037886110075939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15469018037886110075939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (139221162340974990683451 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15469018037886110075939 + (9863283721011575625 : Int) * 9) * (139221162340974990683451 : Int) = (15557787591375214256564 : Int) * 9 * 15469018037886110075939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH5)) = N3.frac (15557787591375214256564) (139221162340974990683451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139221162340974990683451 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (139221162340974990683451 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15557787591375214256564 : Int) * 139221162340974990683451 = (15557787591375214256564 : Int) * 139221162340974990683451 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH5)) = q11EdgeS005G039082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 4 1 q11EdgeS005G039082F04LogH5 q11EdgeS005G039082F04LogH4 q11EdgeS005G039082F04LogH5_exact hBridge32
theorem q11EdgeS005G039082F04LogH3_exact : hsum (q11EdgeS005G039082F04LogY ^ 2) 3 3 = q11EdgeS005G039082F04LogH3 := by
  have hBridge1 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge8 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F04LogH3 = N3.frac (21873034229652070828367425497195008851483111) (152275784854101897459367815221015122038829277) := by simp only [q11EdgeS005G039082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F04LogH4 = N3.frac (15557787591375214256564) (139221162340974990683451) := by simp only [q11EdgeS005G039082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (139221162340974990683451 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21753683550585985351338259317287874576975611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9863283721011575625 : Int) * (15557787591375214256564 : Int) * (21753683550585985351338259317287874576975611 : Int) = (17050097009440782432738025701019182072500 : Int) * 1406274367080555461449 * 139221162340974990683451 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH4) = N3.frac (17050097009440782432738025701019182072500) (21753683550585985351338259317287874576975611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21753683550585985351338259317287874576975611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (152275784854101897459367815221015122038829277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21753683550585985351338259317287874576975611 + (17050097009440782432738025701019182072500 : Int) * 7) * (152275784854101897459367815221015122038829277 : Int) = (21873034229652070828367425497195008851483111 : Int) * 7 * 21753683550585985351338259317287874576975611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH4)) = N3.frac (21873034229652070828367425497195008851483111) (152275784854101897459367815221015122038829277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152275784854101897459367815221015122038829277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (152275784854101897459367815221015122038829277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21873034229652070828367425497195008851483111 : Int) * 152275784854101897459367815221015122038829277 = (21873034229652070828367425497195008851483111 : Int) * 152275784854101897459367815221015122038829277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH4)) = q11EdgeS005G039082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 3 2 q11EdgeS005G039082F04LogH4 q11EdgeS005G039082F04LogH3 q11EdgeS005G039082F04LogH4_exact hBridge32
theorem q11EdgeS005G039082F04LogH2_exact : hsum (q11EdgeS005G039082F04LogY ^ 2) 2 4 = q11EdgeS005G039082F04LogH2 := by
  have hBridge1 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge8 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F04LogH2 = N3.frac (215220232679629260518288356206239593338765506229322963505399889248) (1070707664836984896598011030302059304627651150061438005522330211865) := by simp only [q11EdgeS005G039082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F04LogH3 = N3.frac (21873034229652070828367425497195008851483111) (152275784854101897459367815221015122038829277) := by simp only [q11EdgeS005G039082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (152275784854101897459367815221015122038829277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (214141532967396979319602206060411860925530230012287601104466042373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9863283721011575625 : Int) * (21873034229652070828367425497195008851483111 : Int) * (214141532967396979319602206060411860925530230012287601104466042373 : Int) = (215739942446456239737230029165546482647055243407072480186769375 : Int) * 1406274367080555461449 * 152275784854101897459367815221015122038829277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH3) = N3.frac (215739942446456239737230029165546482647055243407072480186769375) (214141532967396979319602206060411860925530230012287601104466042373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (214141532967396979319602206060411860925530230012287601104466042373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1070707664836984896598011030302059304627651150061438005522330211865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 214141532967396979319602206060411860925530230012287601104466042373 + (215739942446456239737230029165546482647055243407072480186769375 : Int) * 5) * (1070707664836984896598011030302059304627651150061438005522330211865 : Int) = (215220232679629260518288356206239593338765506229322963505399889248 : Int) * 5 * 214141532967396979319602206060411860925530230012287601104466042373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH3)) = N3.frac (215220232679629260518288356206239593338765506229322963505399889248) (1070707664836984896598011030302059304627651150061438005522330211865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1070707664836984896598011030302059304627651150061438005522330211865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1070707664836984896598011030302059304627651150061438005522330211865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (215220232679629260518288356206239593338765506229322963505399889248 : Int) * 1070707664836984896598011030302059304627651150061438005522330211865 = (215220232679629260518288356206239593338765506229322963505399889248 : Int) * 1070707664836984896598011030302059304627651150061438005522330211865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH3)) = q11EdgeS005G039082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 2 3 q11EdgeS005G039082F04LogH3 q11EdgeS005G039082F04LogH2 q11EdgeS005G039082F04LogH3_exact hBridge32
theorem q11EdgeS005G039082F04LogH1_exact : hsum (q11EdgeS005G039082F04LogY ^ 2) 1 5 = q11EdgeS005G039082F04LogH1 := by
  have hBridge1 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge8 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F04LogH1 = N3.frac (302415415669838875215345321180875502829411249602555436764524821436063914104948387806477) (903425246218158266201911778882605557727970760533229145106311263774471770967323405935431) := by simp only [q11EdgeS005G039082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F04LogH2 = N3.frac (215220232679629260518288356206239593338765506229322963505399889248) (1070707664836984896598011030302059304627651150061438005522330211865) := by simp only [q11EdgeS005G039082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1070707664836984896598011030302059304627651150061438005522330211865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (301141748739386088733970592960868519242656920177743048368770421258157256989107801978477 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9863283721011575625 : Int) * (215220232679629260518288356206239593338765506229322963505399889248 : Int) * (301141748739386088733970592960868519242656920177743048368770421258157256989107801978477 : Int) = (424555643484262160458242740002327862251443141604129465251466725968885705280195276000 : Int) * 1406274367080555461449 * 1070707664836984896598011030302059304627651150061438005522330211865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH2) = N3.frac (424555643484262160458242740002327862251443141604129465251466725968885705280195276000) (301141748739386088733970592960868519242656920177743048368770421258157256989107801978477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (301141748739386088733970592960868519242656920177743048368770421258157256989107801978477 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (903425246218158266201911778882605557727970760533229145106311263774471770967323405935431 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 301141748739386088733970592960868519242656920177743048368770421258157256989107801978477 + (424555643484262160458242740002327862251443141604129465251466725968885705280195276000 : Int) * 3) * (903425246218158266201911778882605557727970760533229145106311263774471770967323405935431 : Int) = (302415415669838875215345321180875502829411249602555436764524821436063914104948387806477 : Int) * 3 * 301141748739386088733970592960868519242656920177743048368770421258157256989107801978477 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH2)) = N3.frac (302415415669838875215345321180875502829411249602555436764524821436063914104948387806477) (903425246218158266201911778882605557727970760533229145106311263774471770967323405935431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (903425246218158266201911778882605557727970760533229145106311263774471770967323405935431 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (903425246218158266201911778882605557727970760533229145106311263774471770967323405935431 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (302415415669838875215345321180875502829411249602555436764524821436063914104948387806477 : Int) * 903425246218158266201911778882605557727970760533229145106311263774471770967323405935431 = (302415415669838875215345321180875502829411249602555436764524821436063914104948387806477 : Int) * 903425246218158266201911778882605557727970760533229145106311263774471770967323405935431 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH2)) = q11EdgeS005G039082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 1 4 q11EdgeS005G039082F04LogH2 q11EdgeS005G039082F04LogH1 q11EdgeS005G039082F04LogH2_exact hBridge32
theorem q11EdgeS005G039082F04LogH0_exact : hsum (q11EdgeS005G039082F04LogY ^ 2) 0 6 = q11EdgeS005G039082F04LogH0 := by
  have hBridge1 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge8 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F04LogH0 = N3.frac (424482191792131589346247213783071880811243099851938561197499511471286154296987882299657260349455503018007548) (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173) := by simp only [q11EdgeS005G039082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F04LogH1 = N3.frac (302415415669838875215345321180875502829411249602555436764524821436063914104948387806477) (903425246218158266201911778882605557727970760533229145106311263774471770967323405935431) := by simp only [q11EdgeS005G039082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (903425246218158266201911778882605557727970760533229145106311263774471770967323405935431 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9863283721011575625 : Int) * (302415415669838875215345321180875502829411249602555436764524821436063914104948387806477 : Int) * (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 : Int) = (994269682119756912016826351475586825089505263403864154345254387449486132981005185447510195214173116774375 : Int) * 1406274367080555461449 * 903425246218158266201911778882605557727970760533229145106311263774471770967323405935431 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH1) = N3.frac (994269682119756912016826351475586825089505263403864154345254387449486132981005185447510195214173116774375) (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 + (994269682119756912016826351475586825089505263403864154345254387449486132981005185447510195214173116774375 : Int) * 1) * (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 : Int) = (424482191792131589346247213783071880811243099851938561197499511471286154296987882299657260349455503018007548 : Int) * 1 * 423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH1)) = N3.frac (424482191792131589346247213783071880811243099851938561197499511471286154296987882299657260349455503018007548) (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (424482191792131589346247213783071880811243099851938561197499511471286154296987882299657260349455503018007548 : Int) * 423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 = (424482191792131589346247213783071880811243099851938561197499511471286154296987882299657260349455503018007548 : Int) * 423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082F04LogY ^ 2) * q11EdgeS005G039082F04LogH1)) = q11EdgeS005G039082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 0 5 q11EdgeS005G039082F04LogH1 q11EdgeS005G039082F04LogH0 q11EdgeS005G039082F04LogH1_exact hBridge32
theorem q11EdgeS005G039082F04LogP0_exact : (q11EdgeS005G039082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082F04LogP0 := by
  have hBridge1 : q11EdgeS005G039082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082F04LogP1_exact : (q11EdgeS005G039082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082F04LogP1 := by
  have hBridge1 : q11EdgeS005G039082F04LogP1 = N3.frac (9863283721011575625) (1406274367080555461449) := by simp only [q11EdgeS005G039082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge10 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9863283721011575625 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 1 * 1406274367080555461449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F04LogP0 * (q11EdgeS005G039082F04LogY ^ 2)) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9863283721011575625 : Int) * 1406274367080555461449 = (9863283721011575625 : Int) * 1406274367080555461449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F04LogP0 * (q11EdgeS005G039082F04LogY ^ 2)) = q11EdgeS005G039082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 0 q11EdgeS005G039082F04LogP0 q11EdgeS005G039082F04LogP1 q11EdgeS005G039082F04LogP0_exact hBridge19
theorem q11EdgeS005G039082F04LogP2_exact : (q11EdgeS005G039082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082F04LogP2 := by
  have hBridge1 : q11EdgeS005G039082F04LogP2 = N3.frac (97284365761171953188245935245094140625) (1977607595507816850121659937935261325179601) := by simp only [q11EdgeS005G039082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F04LogP1 = N3.frac (9863283721011575625) (1406274367080555461449) := by simp only [q11EdgeS005G039082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge10 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge9.trans hBridge8
  have hInt11 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1977607595507816850121659937935261325179601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9863283721011575625 : Int) * (9863283721011575625 : Int) * (1977607595507816850121659937935261325179601 : Int) = (97284365761171953188245935245094140625 : Int) * 1406274367080555461449 * 1406274367080555461449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F04LogP1 * (q11EdgeS005G039082F04LogY ^ 2)) = N3.frac (97284365761171953188245935245094140625) (1977607595507816850121659937935261325179601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1977607595507816850121659937935261325179601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1977607595507816850121659937935261325179601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (97284365761171953188245935245094140625 : Int) * 1977607595507816850121659937935261325179601 = (97284365761171953188245935245094140625 : Int) * 1977607595507816850121659937935261325179601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F04LogP1 * (q11EdgeS005G039082F04LogY ^ 2)) = q11EdgeS005G039082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 1 q11EdgeS005G039082F04LogP1 q11EdgeS005G039082F04LogP2 q11EdgeS005G039082F04LogP1_exact hBridge19
theorem q11EdgeS005G039082F04LogP3_exact : (q11EdgeS005G039082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082F04LogP3 := by
  have hBridge1 : q11EdgeS005G039082F04LogP3 = N3.frac (959543301121103227099814347737981871693218758486572265625) (2781058869706454276877950728057296895136756233925813001356701849) := by simp only [q11EdgeS005G039082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F04LogP2 = N3.frac (97284365761171953188245935245094140625) (1977607595507816850121659937935261325179601) := by simp only [q11EdgeS005G039082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge10 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge9.trans hBridge8
  have hInt11 : (1977607595507816850121659937935261325179601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2781058869706454276877950728057296895136756233925813001356701849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (97284365761171953188245935245094140625 : Int) * (9863283721011575625 : Int) * (2781058869706454276877950728057296895136756233925813001356701849 : Int) = (959543301121103227099814347737981871693218758486572265625 : Int) * 1977607595507816850121659937935261325179601 * 1406274367080555461449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F04LogP2 * (q11EdgeS005G039082F04LogY ^ 2)) = N3.frac (959543301121103227099814347737981871693218758486572265625) (2781058869706454276877950728057296895136756233925813001356701849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2781058869706454276877950728057296895136756233925813001356701849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2781058869706454276877950728057296895136756233925813001356701849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (959543301121103227099814347737981871693218758486572265625 : Int) * 2781058869706454276877950728057296895136756233925813001356701849 = (959543301121103227099814347737981871693218758486572265625 : Int) * 2781058869706454276877950728057296895136756233925813001356701849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F04LogP2 * (q11EdgeS005G039082F04LogY ^ 2)) = q11EdgeS005G039082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 2 q11EdgeS005G039082F04LogP2 q11EdgeS005G039082F04LogP3 q11EdgeS005G039082F04LogP2_exact hBridge19
theorem q11EdgeS005G039082F04LogP4_exact : (q11EdgeS005G039082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082F04LogP4 := by
  have hBridge1 : q11EdgeS005G039082F04LogP4 = N3.frac (9464247821553485822839204868709467056923869763075957640020356518707275390625) (3910931801810208944597020687803487262891648313996662965828187289066977363494906519201) := by simp only [q11EdgeS005G039082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F04LogP3 = N3.frac (959543301121103227099814347737981871693218758486572265625) (2781058869706454276877950728057296895136756233925813001356701849) := by simp only [q11EdgeS005G039082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge10 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge9.trans hBridge8
  have hInt11 : (2781058869706454276877950728057296895136756233925813001356701849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3910931801810208944597020687803487262891648313996662965828187289066977363494906519201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (959543301121103227099814347737981871693218758486572265625 : Int) * (9863283721011575625 : Int) * (3910931801810208944597020687803487262891648313996662965828187289066977363494906519201 : Int) = (9464247821553485822839204868709467056923869763075957640020356518707275390625 : Int) * 2781058869706454276877950728057296895136756233925813001356701849 * 1406274367080555461449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F04LogP3 * (q11EdgeS005G039082F04LogY ^ 2)) = N3.frac (9464247821553485822839204868709467056923869763075957640020356518707275390625) (3910931801810208944597020687803487262891648313996662965828187289066977363494906519201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3910931801810208944597020687803487262891648313996662965828187289066977363494906519201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3910931801810208944597020687803487262891648313996662965828187289066977363494906519201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9464247821553485822839204868709467056923869763075957640020356518707275390625 : Int) * 3910931801810208944597020687803487262891648313996662965828187289066977363494906519201 = (9464247821553485822839204868709467056923869763075957640020356518707275390625 : Int) * 3910931801810208944597020687803487262891648313996662965828187289066977363494906519201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F04LogP3 * (q11EdgeS005G039082F04LogY ^ 2)) = q11EdgeS005G039082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 3 q11EdgeS005G039082F04LogP3 q11EdgeS005G039082F04LogP4 q11EdgeS005G039082F04LogP3_exact hBridge19
theorem q11EdgeS005G039082F04LogP5_exact : (q11EdgeS005G039082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082F04LogP5 := by
  have hBridge1 : q11EdgeS005G039082F04LogP5 = N3.frac (93348561469947764230903589451454031772001339995072024247224566691738461964042339420318603515625) (5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249) := by simp only [q11EdgeS005G039082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F04LogP4 = N3.frac (9464247821553485822839204868709467056923869763075957640020356518707275390625) (3910931801810208944597020687803487262891648313996662965828187289066977363494906519201) := by simp only [q11EdgeS005G039082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge10 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge9.trans hBridge8
  have hInt11 : (3910931801810208944597020687803487262891648313996662965828187289066977363494906519201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9464247821553485822839204868709467056923869763075957640020356518707275390625 : Int) * (9863283721011575625 : Int) * (5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249 : Int) = (93348561469947764230903589451454031772001339995072024247224566691738461964042339420318603515625 : Int) * 3910931801810208944597020687803487262891648313996662965828187289066977363494906519201 * 1406274367080555461449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F04LogP4 * (q11EdgeS005G039082F04LogY ^ 2)) = N3.frac (93348561469947764230903589451454031772001339995072024247224566691738461964042339420318603515625) (5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (93348561469947764230903589451454031772001339995072024247224566691738461964042339420318603515625 : Int) * 5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249 = (93348561469947764230903589451454031772001339995072024247224566691738461964042339420318603515625 : Int) * 5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F04LogP4 * (q11EdgeS005G039082F04LogY ^ 2)) = q11EdgeS005G039082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 4 q11EdgeS005G039082F04LogP4 q11EdgeS005G039082F04LogP5 q11EdgeS005G039082F04LogP4_exact hBridge19
theorem q11EdgeS005G039082F04LogP6_exact : (q11EdgeS005G039082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082F04LogP6 := by
  have hBridge1 : q11EdgeS005G039082F04LogP6 = N3.frac (920723346726384181600883023045319224719241587940110889991447803682579575954327548792957576294369757175445556640625) (7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801) := by simp only [q11EdgeS005G039082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F04LogP5 = N3.frac (93348561469947764230903589451454031772001339995072024247224566691738461964042339420318603515625) (5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249) := by simp only [q11EdgeS005G039082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge10 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge9.trans hBridge8
  have hInt11 : (5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (93348561469947764230903589451454031772001339995072024247224566691738461964042339420318603515625 : Int) * (9863283721011575625 : Int) * (7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801 : Int) = (920723346726384181600883023045319224719241587940110889991447803682579575954327548792957576294369757175445556640625 : Int) * 5499843144285867953691303732877873947872124605045905156404600741348528157974115287197529222782354933782249 * 1406274367080555461449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F04LogP5 * (q11EdgeS005G039082F04LogY ^ 2)) = N3.frac (920723346726384181600883023045319224719241587940110889991447803682579575954327548792957576294369757175445556640625) (7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (920723346726384181600883023045319224719241587940110889991447803682579575954327548792957576294369757175445556640625 : Int) * 7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801 = (920723346726384181600883023045319224719241587940110889991447803682579575954327548792957576294369757175445556640625 : Int) * 7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F04LogP5 * (q11EdgeS005G039082F04LogY ^ 2)) = q11EdgeS005G039082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04LogY ^ 2) 5 q11EdgeS005G039082F04LogP5 q11EdgeS005G039082F04LogP6 q11EdgeS005G039082F04LogP5_exact hBridge19
def q11EdgeS005G039082F04LogPositive : QI := ⟨((202068141759 : Rat) / 68719476736), ((1616545134073 : Rat) / 549755813888)⟩
theorem q11EdgeS005G039082F04LogPositive_exact : logPos q11EdgeS005G039082F04LogArgument q11EdgeS005G039082F04LogK = q11EdgeS005G039082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082F04LogArgument q11EdgeS005G039082F04LogK q11EdgeS005G039082F04LogDown q11EdgeS005G039082F04LogUp q11EdgeS005G039082F04LogY q11EdgeS005G039082F04LogH0 q11EdgeS005G039082F04LogP6 q11EdgeS005G039082F04LogPositive
    q11EdgeS005G039082F04LogDown_exact q11EdgeS005G039082F04LogUp_exact q11EdgeS005G039082F04LogY_exact q11EdgeS005G039082F04LogH0_exact q11EdgeS005G039082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F04LogDown = N3.frac (20320455709) (17179869184) := by simp only [q11EdgeS005G039082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082F04LogUp = N3.frac (1300509165377) (1099511627776) := by simp only [q11EdgeS005G039082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082F04LogY = N3.frac (3140586525) (37500324893) := by simp only [q11EdgeS005G039082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082F04LogH0 = N3.frac (424482191792131589346247213783071880811243099851938561197499511471286154296987882299657260349455503018007548) (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173) := by simp only [q11EdgeS005G039082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082F04LogP6 = N3.frac (920723346726384181600883023045319224719241587940110889991447803682579575954327548792957576294369757175445556640625) (7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801) := by simp only [q11EdgeS005G039082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 17179869184 < (20320455709 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (37500324893 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 37500324893 ≤ (3140586525 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G039082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3140586525 : Int) * (424482191792131589346247213783071880811243099851938561197499511471286154296987882299657260349455503018007548 : Int) * (15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489 : Int) = (1333123051644834070527657558925909821982196147894227740424754829420804220604190991238589603971916743865451337597090700 : Int) * 37500324893 * 423487922110011832434230387431596293986153594588534697043154257083836668164006877114209750154241329901233173 := by decide +kernel
  have hBridge21 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogH0) = N3.frac (1333123051644834070527657558925909821982196147894227740424754829420804220604190991238589603971916743865451337597090700) (15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1333123051644834070527657558925909821982196147894227740424754829420804220604190991238589603971916743865451337597090700 : Int) * (15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489 : Int) = (2666246103289668141055315117851819643964392295788455480849509658841608441208381982477179207943833487730902675194181400 : Int) * 1 * 15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogH0)) = N3.frac (2666246103289668141055315117851819643964392295788455480849509658841608441208381982477179207943833487730902675194181400) (15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (290038329195158376946424662191741765116578249852382802779283889812834839225042652032015333160522042354311479840628839331929317986048313293 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3140586525 : Int) * (920723346726384181600883023045319224719241587940110889991447803682579575954327548792957576294369757175445556640625 : Int) * (290038329195158376946424662191741765116578249852382802779283889812834839225042652032015333160522042354311479840628839331929317986048313293 : Int) = (2891611335981785022708886150277394021476697039304314768112898337486354793482375115175442579006757092752726376056671142578125 : Int) * 37500324893 * 7734288436772941026007890650936653609450056394538949648968415667129693292202663158191303437689980291827854053697113907080018801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) = N3.frac (2891611335981785022708886150277394021476697039304314768112898337486354793482375115175442579006757092752726376056671142578125) (290038329195158376946424662191741765116578249852382802779283889812834839225042652032015333160522042354311479840628839331929317986048313293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (37500324893 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3140586525 : Int) * (3140586525 : Int) * (1406274367080555461449 : Int) = (9863283721011575625 : Int) * 37500324893 * 37500324893 := by decide +kernel
  have hBridge36 : (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) = N3.frac (9863283721011575625) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G039082F04LogY ^ 2) = (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogY) := pow_two q11EdgeS005G039082F04LogY
  have hBridge38 : (q11EdgeS005G039082F04LogY ^ 2) = N3.frac (9863283721011575625) (1406274367080555461449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1406274367080555461449 - (9863283721011575625 : Int) * 1) * (1406274367080555461449 : Int) = (1396411083359543885824 : Int) * 1 * 1406274367080555461449 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2)) = N3.frac (1396411083359543885824) (1406274367080555461449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (290038329195158376946424662191741765116578249852382802779283889812834839225042652032015333160522042354311479840628839331929317986048313293 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1406274367080555461449 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (288004067320102717112845668211200313077017092720204090226118467464882063085308948687618810135617926927877368591492729260215828531975815168 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1396411083359543885824 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2891611335981785022708886150277394021476697039304314768112898337486354793482375115175442579006757092752726376056671142578125 : Int) * 1406274367080555461449 * (288004067320102717112845668211200313077017092720204090226118467464882063085308948687618810135617926927877368591492729260215828531975815168 : Int) = (2891611335981785022708886150277394021476697039304314768112898337486354793482375115175442579006757092752726376056671142578125 : Int) * 290038329195158376946424662191741765116578249852382802779283889812834839225042652032015333160522042354311479840628839331929317986048313293 * (1396411083359543885824 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) / ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2))) = N3.frac (2891611335981785022708886150277394021476697039304314768112898337486354793482375115175442579006757092752726376056671142578125) (288004067320102717112845668211200313077017092720204090226118467464882063085308948687618810135617926927877368591492729260215828531975815168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (288004067320102717112845668211200313077017092720204090226118467464882063085308948687618810135617926927877368591492729260215828531975815168 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (144002033660051358556422834105600156538508546360102045113059233732441031542654474343809405067808963463938684295746364630107914265987907584 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2891611335981785022708886150277394021476697039304314768112898337486354793482375115175442579006757092752726376056671142578125 : Int) * (144002033660051358556422834105600156538508546360102045113059233732441031542654474343809405067808963463938684295746364630107914265987907584 : Int) = (2891611335981785022708886150277394021476697039304314768112898337486354793482375115175442579006757092752726376056671142578125 : Int) * 1 * 288004067320102717112845668211200313077017092720204090226118467464882063085308948687618810135617926927877368591492729260215828531975815168 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) / ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2)))) = N3.frac (2891611335981785022708886150277394021476697039304314768112898337486354793482375115175442579006757092752726376056671142578125) (144002033660051358556422834105600156538508546360102045113059233732441031542654474343809405067808963463938684295746364630107914265987907584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G039082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G039082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G039082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G039082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1300509165377 : Int) * 17179869184 - (20320455709 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge70 : (q11EdgeS005G039082F04LogUp - q11EdgeS005G039082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1300509165376 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (20320455709 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 17179869184 * (1300509165376 : Int) = (1 : Int) * 1099511627776 * (20320455709 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G039082F04LogUp - q11EdgeS005G039082F04LogDown) / q11EdgeS005G039082F04LogDown) = N3.frac (1) (1300509165376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (144002033660051358556422834105600156538508546360102045113059233732441031542654474343809405067808963463938684295746364630107914265987907584 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2666246103289668141055315117851819643964392295788455480849509658841608441208381982477179207943833487730902675194181400 : Int) * 144002033660051358556422834105600156538508546360102045113059233732441031542654474343809405067808963463938684295746364630107914265987907584 - (2891611335981785022708886150277394021476697039304314768112898337486354793482375115175442579006757092752726376056671142578125 : Int) * 15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489) * (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 : Int) = (1861587804798721263977886752319338739841552243369839919942403175855772350905349035838394831440873697721677198980403770248508193477393721175 : Int) * 15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489 * 144002033660051358556422834105600156538508546360102045113059233732441031542654474343809405067808963463938684295746364630107914265987907584 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) / ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2))))) = N3.frac (1861587804798721263977886752319338739841552243369839919942403175855772350905349035838394831440873697721677198980403770248508193477393721175) (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G039082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1861587804798721263977886752319338739841552243369839919942403175855772350905349035838394831440873697721677198980403770248508193477393721175 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968) * (5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000 : Int) = (15547030316218617979499993737622291546992274843687735820215442969754910083359181739503507087183199665022553756549534968560201351233322206115985252934174787 : Int) * 11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) / ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2))))) + ((q11EdgeS005G039082F04LogK : Rat) * L2.lo)) = N3.frac (15547030316218617979499993737622291546992274843687735820215442969754910083359181739503507087183199665022553756549534968560201351233322206115985252934174787) (5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (144002033660051358556422834105600156538508546360102045113059233732441031542654474343809405067808963463938684295746364630107914265987907584 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2666246103289668141055315117851819643964392295788455480849509658841608441208381982477179207943833487730902675194181400 : Int) * 144002033660051358556422834105600156538508546360102045113059233732441031542654474343809405067808963463938684295746364630107914265987907584 + (2891611335981785022708886150277394021476697039304314768112898337486354793482375115175442579006757092752726376056671142578125 : Int) * 15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489) * (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 : Int) = (1861587804799166572123627947212835908308694962049147331286456040330061737249321934476591117208610715878844239572687690110420920833350752425 : Int) * 15880934667386921804357914583098124838095501840469857791921611082159921795096887700469191897732406733224639588849275489 * 144002033660051358556422834105600156538508546360102045113059233732441031542654474343809405067808963463938684295746364630107914265987907584 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) / ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2))))) = N3.frac (1861587804799166572123627947212835908308694962049147331286456040330061737249321934476591117208610715878844239572687690110420920833350752425) (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1300509165376 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1861587804799166572123627947212835908308694962049147331286456040330061737249321934476591117208610715878844239572687690110420920833350752425 : Int) * 1300509165376 + (1 : Int) * 11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968) * (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 : Int) = (1861587804807692584001920380578814227485340952116465515702646771391320998823510438620573460436723193760882847507508943067357736395669428393 : Int) * 11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 * 1300509165376 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) / ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2))))) + ((q11EdgeS005G039082F04LogUp - q11EdgeS005G039082F04LogDown) / q11EdgeS005G039082F04LogDown)) = N3.frac (1861587804807692584001920380578814227485340952116465515702646771391320998823510438620573460436723193760882847507508943067357736395669428393) (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G039082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1861587804807692584001920380578814227485340952116465515702646771391320998823510438620573460436723193760882847507508943067357736395669428393 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968) * (5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000 : Int) = (15547030316222895838266733704313676485270075852699553010373382989273981699442795920436396294408516224879492569419555994010785122787012919771491977098147773 : Int) * 11088156591823954608844558226131212053465158069727857473705560997397959428784394524473324190221290186723278690772470076518309398481068883968 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) / ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2))))) + ((q11EdgeS005G039082F04LogUp - q11EdgeS005G039082F04LogDown) / q11EdgeS005G039082F04LogDown)) + ((q11EdgeS005G039082F04LogK : Rat) * L2.hi)) = N3.frac (15547030316222895838266733704313676485270075852699553010373382989273981699442795920436396294408516224879492569419555994010785122787012919771491977098147773) (5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3233090268144 : Int) * 5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000 ≤ (15547030316218617979499993737622291546992274843687735820215442969754910083359181739503507087183199665022553756549534968560201351233322206115985252934174787 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (15547030316218617979499993737622291546992274843687735820215442969754910083359181739503507087183199665022553756549534968560201351233322206115985252934174787 : Int) * 1099511627776 < ((3233090268144 : Int)+1) * 5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) / ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2))))) + ((q11EdgeS005G039082F04LogK : Rat) * L2.lo))) = N3.frac (3233090268144) 1099511627776 := root129_rdn_cert (3233090268144 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3233090268146 : Int)-1) * 5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000 < (15547030316222895838266733704313676485270075852699553010373382989273981699442795920436396294408516224879492569419555994010785122787012919771491977098147773 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (15547030316222895838266733704313676485270075852699553010373382989273981699442795920436396294408516224879492569419555994010785122787012919771491977098147773 : Int) * 1099511627776 ≤ (3233090268146 : Int) * 5287245078956582359716681588235479380352572474349907624104290484141330446617314588772451491461415379869117112528071439990191172829184000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) / ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2))))) + ((q11EdgeS005G039082F04LogUp - q11EdgeS005G039082F04LogDown) / q11EdgeS005G039082F04LogDown)) + ((q11EdgeS005G039082F04LogK : Rat) * L2.hi))) = N3.frac (3233090268146) 1099511627776 := root129_rup_cert (3233090268146 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G039082F04LogPositive.lo = N3.frac (202068141759) (68719476736) := by simp only [q11EdgeS005G039082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G039082F04LogPositive.hi = N3.frac (1616545134073) (549755813888) := by simp only [q11EdgeS005G039082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3233090268144 : Int) * 68719476736 = (202068141759 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) / ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2))))) + ((q11EdgeS005G039082F04LogK : Rat) * L2.lo))) = q11EdgeS005G039082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3233090268146 : Int) * 549755813888 = (1616545134073 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082F04LogY * q11EdgeS005G039082F04LogP6) / ((1 : Rat) - (q11EdgeS005G039082F04LogY ^ 2))))) + ((q11EdgeS005G039082F04LogUp - q11EdgeS005G039082F04LogDown) / q11EdgeS005G039082F04LogDown)) + ((q11EdgeS005G039082F04LogK : Rat) * L2.hi))) = q11EdgeS005G039082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G039082F04LogValue : QI := ⟨((202068141759 : Rat) / 68719476736), ((1616545134073 : Rat) / 549755813888)⟩
theorem q11EdgeS005G039082F04LogValue_exact : logI q11EdgeS005G039082F04LogArgument = q11EdgeS005G039082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082F04LogArgument q11EdgeS005G039082F04LogK q11EdgeS005G039082F04LogPositive q11EdgeS005G039082F04LogValue q11EdgeS005G039082F04LogK_exact q11EdgeS005G039082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F04LogArgument = N3.frac (20863038301576235790918315309562054039642654557535801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (20863038301576235790918315309562054039642654557535801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082F04LogPositive.lo = N3.frac (202068141759) (68719476736) := by simp only [q11EdgeS005G039082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082F04LogPositive.hi = N3.frac (1616545134073) (549755813888) := by simp only [q11EdgeS005G039082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082F04LogValue.lo = N3.frac (202068141759) (68719476736) := by simp only [q11EdgeS005G039082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082F04LogValue.hi = N3.frac (1616545134073) (549755813888) := by simp only [q11EdgeS005G039082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (202068141759 : Int) * 68719476736 = (202068141759 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082F04LogPositive.lo = q11EdgeS005G039082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1616545134073 : Int) * 549755813888 = (1616545134073 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082F04LogPositive.hi = q11EdgeS005G039082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082F04AtanMagnitude : Rat := ((144437418434804003850562901 : Rat) / 932983100370150000000000)
def q11EdgeS005G039082F04AtanReduced : Rat := ((932983100370150000000000 : Rat) / 144437418434804003850562901)
def q11EdgeS005G039082F04AtanRatio : Rat := ((932983100370150000000000 : Rat) / 144437418434804003850562901)
def q11EdgeS005G039082F04AtanDown : Rat := ((221944255 : Rat) / 34359738368)
def q11EdgeS005G039082F04AtanUp : Rat := ((7102216161 : Rat) / 1099511627776)
def q11EdgeS005G039082F04AtanIndex : Nat := 0
theorem q11EdgeS005G039082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082F04AtanArgument = q11EdgeS005G039082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082F04AtanArgument = N3.frac (144437418434804003850562901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 932983100370150000000000 ≤ (144437418434804003850562901 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G039082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G039082F04AtanMagnitude = N3.frac (144437418434804003850562901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (144437418434804003850562901 : Int) * 932983100370150000000000 = (144437418434804003850562901 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G039082F04AtanArgument = q11EdgeS005G039082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G039082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082F04AtanMagnitude = q11EdgeS005G039082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G039082F04AtanMagnitude = N3.frac (144437418434804003850562901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 932983100370150000000000 < (144437418434804003850562901 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (144437418434804003850562901 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (144437418434804003850562901 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 932983100370150000000000 * (144437418434804003850562901 : Int) = (932983100370150000000000 : Int) * 1 * (144437418434804003850562901 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082F04AtanMagnitude) = N3.frac (932983100370150000000000) (144437418434804003850562901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082F04AtanReduced = N3.frac (932983100370150000000000) (144437418434804003850562901) := by simp only [q11EdgeS005G039082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (144437418434804003850562901 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (144437418434804003850562901 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (932983100370150000000000 : Int) * 144437418434804003850562901 = (932983100370150000000000 : Int) * 144437418434804003850562901 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082F04AtanMagnitude) = q11EdgeS005G039082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082F04AtanIndex_exact : atIdx q11EdgeS005G039082F04AtanReduced = q11EdgeS005G039082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G039082F04AtanReduced = N3.frac (932983100370150000000000) (144437418434804003850562901) := by simp only [q11EdgeS005G039082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (144437418434804003850562901 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (932983100370150000000000 : Int) * 8 < (1 : Int) * 144437418434804003850562901 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082F04AtanIndex]
theorem q11EdgeS005G039082F04AtanRatio_exact : (q11EdgeS005G039082F04AtanReduced - (q11EdgeS005G039082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082F04AtanReduced * ((q11EdgeS005G039082F04AtanIndex : Rat) / 4)) = q11EdgeS005G039082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G039082F04AtanReduced = N3.frac (932983100370150000000000) (144437418434804003850562901) := by simp only [q11EdgeS005G039082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (144437418434804003850562901 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (144437418434804003850562901 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((932983100370150000000000 : Int) * 1 - (0 : Int) * 144437418434804003850562901) * (144437418434804003850562901 : Int) = (932983100370150000000000 : Int) * 144437418434804003850562901 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082F04AtanReduced - ((q11EdgeS005G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (932983100370150000000000) (144437418434804003850562901) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (144437418434804003850562901 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (932983100370150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 144437418434804003850562901 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F04AtanReduced * ((q11EdgeS005G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082F04AtanReduced * ((q11EdgeS005G039082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (144437418434804003850562901 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (144437418434804003850562901 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (932983100370150000000000 : Int) * 1 * (144437418434804003850562901 : Int) = (932983100370150000000000 : Int) * 144437418434804003850562901 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082F04AtanReduced - ((q11EdgeS005G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082F04AtanReduced * ((q11EdgeS005G039082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (932983100370150000000000) (144437418434804003850562901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082F04AtanRatio = N3.frac (932983100370150000000000) (144437418434804003850562901) := by simp only [q11EdgeS005G039082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (144437418434804003850562901 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (144437418434804003850562901 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (932983100370150000000000 : Int) * 144437418434804003850562901 = (932983100370150000000000 : Int) * 144437418434804003850562901 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082F04AtanReduced - ((q11EdgeS005G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082F04AtanReduced * ((q11EdgeS005G039082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082F04AtanDown_exact : rdn q11EdgeS005G039082F04AtanRatio = q11EdgeS005G039082F04AtanDown := by
  have hBridge1 : q11EdgeS005G039082F04AtanRatio = N3.frac (932983100370150000000000) (144437418434804003850562901) := by simp only [q11EdgeS005G039082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (144437418434804003850562901 : Nat) := by decide +kernel
  have hInt3 : (7102216160 : Int) * 144437418434804003850562901 ≤ (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 < ((7102216160 : Int)+1) * 144437418434804003850562901 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082F04AtanRatio) = N3.frac (7102216160) 1099511627776 := root129_rdn_cert (7102216160 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7102216160 : Int) * 34359738368 = (221944255 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082F04AtanRatio) = q11EdgeS005G039082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082F04AtanUp_exact : rup q11EdgeS005G039082F04AtanRatio = q11EdgeS005G039082F04AtanUp := by
  have hBridge1 : q11EdgeS005G039082F04AtanRatio = N3.frac (932983100370150000000000) (144437418434804003850562901) := by simp only [q11EdgeS005G039082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (144437418434804003850562901 : Nat) := by decide +kernel
  have hInt3 : ((7102216161 : Int)-1) * 144437418434804003850562901 < (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 ≤ (7102216161 : Int) * 144437418434804003850562901 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082F04AtanRatio) = N3.frac (7102216161) 1099511627776 := root129_rup_cert (7102216161 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082F04AtanUp = N3.frac (7102216161) (1099511627776) := by simp only [q11EdgeS005G039082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7102216161 : Int) * 1099511627776 = (7102216161 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082F04AtanRatio) = q11EdgeS005G039082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082F04AtanH0 : Rat := ((1589372436024139663755925554893972621437101472880340369097255019998764865093010797343855219076641328192302657 : Rat) / (693 * 2 ^ 350))
def q11EdgeS005G039082F04AtanH1 : Rat := ((448745280032418198670098104772745805438009471800936499840541487901582433700570527927871 : Rat) / (693 * 2 ^ 280))
def q11EdgeS005G039082F04AtanH2 : Rat := ((1140300673924755511243544981288083744088556231605620651527334578757 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS005G039082F04AtanH3 : Rat := ((137981383129114458305157291810666885736711999 : Rat) / (693 * 2 ^ 140))
def q11EdgeS005G039082F04AtanH4 : Rat := ((12986064494620576792439 : Rat) / (99 * 2 ^ 70))
def q11EdgeS005G039082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082F04AtanP1 : Rat := ((49259252327505025 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G039082F04AtanP2 : Rat := ((2426473939864809222742141400250625 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G039082F04AtanP3 : Rat := ((119526292069915891772252115368973987875115946890625 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G039082F04AtanP4 : Rat := ((5887775780843049804129199441262086000403991080493458376812812890625 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G039082F04AtanP5 : Rat := ((290027432836320717049548423012966858580097805554238659451720405042685018564462890625 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G039082F04AtanP6 : Rat := ((14286534495982838595709439600728616272017686331889638104560548285241869632606238846025195605712890625 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G039082F04AtanH6_exact : hsum (-q11EdgeS005G039082F04AtanDown ^ 2) 6 0 = q11EdgeS005G039082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge8 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (-49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082F04AtanH5_exact : hsum (-q11EdgeS005G039082F04AtanDown ^ 2) 5 1 = q11EdgeS005G039082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge8 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (-49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-49259252327505025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH6)) = q11EdgeS005G039082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F04AtanDown ^ 2) 5 0 q11EdgeS005G039082F04AtanH6 q11EdgeS005G039082F04AtanH5 q11EdgeS005G039082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ca4dd920facb8614 : q11EdgeS005G039082F04AtanH4 = N3.frac (12986064494620576792439) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanH4_exact : hsum (-q11EdgeS005G039082F04AtanDown ^ 2) 4 2 = q11EdgeS005G039082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge8 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (-49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F04AtanH4 = N3.frac (12986064494620576792439) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ca4dd920facb8614
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-49259252327505025 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-49259252327505025 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH5) = N3.frac (-49259252327505025) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-49259252327505025 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12986064494620576792439 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH5)) = N3.frac (12986064494620576792439) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12986064494620576792439 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12986064494620576792439 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH5)) = q11EdgeS005G039082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F04AtanDown ^ 2) 4 1 q11EdgeS005G039082F04AtanH5 q11EdgeS005G039082F04AtanH4 q11EdgeS005G039082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8784804ec38e7c9d : q11EdgeS005G039082F04AtanH3 = N3.frac (137981383129114458305157291810666885736711999) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanH3_exact : hsum (-q11EdgeS005G039082F04AtanDown ^ 2) 3 3 = q11EdgeS005G039082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge8 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (-49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F04AtanH3 = N3.frac (137981383129114458305157291810666885736711999) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_8784804ec38e7c9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F04AtanH4 = N3.frac (12986064494620576792439) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ca4dd920facb8614
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-49259252327505025 : Int) * (12986064494620576792439 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-639683827681769013566428763550154505975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH4) = N3.frac (-639683827681769013566428763550154505975) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-639683827681769013566428763550154505975 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137981383129114458305157291810666885736711999 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH4)) = N3.frac (137981383129114458305157291810666885736711999) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137981383129114458305157291810666885736711999 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137981383129114458305157291810666885736711999 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH4)) = q11EdgeS005G039082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F04AtanDown ^ 2) 3 2 q11EdgeS005G039082F04AtanH4 q11EdgeS005G039082F04AtanH3 q11EdgeS005G039082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_47aa020056f23066 : q11EdgeS005G039082F04AtanH2 = N3.frac (1140300673924755511243544981288083744088556231605620651527334578757) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanH2_exact : hsum (-q11EdgeS005G039082F04AtanDown ^ 2) 2 4 = q11EdgeS005G039082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge8 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (-49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F04AtanH2 = N3.frac (1140300673924755511243544981288083744088556231605620651527334578757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_47aa020056f23066
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F04AtanH3 = N3.frac (137981383129114458305157291810666885736711999) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_8784804ec38e7c9d
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-49259252327505025 : Int) * (137981383129114458305157291810666885736711999 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-6796859768055193969732444832031172895944655690038754650294975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH3) = N3.frac (-6796859768055193969732444832031172895944655690038754650294975) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-6796859768055193969732444832031172895944655690038754650294975 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1140300673924755511243544981288083744088556231605620651527334578757 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH3)) = N3.frac (1140300673924755511243544981288083744088556231605620651527334578757) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1140300673924755511243544981288083744088556231605620651527334578757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1140300673924755511243544981288083744088556231605620651527334578757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH3)) = q11EdgeS005G039082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F04AtanDown ^ 2) 2 3 q11EdgeS005G039082F04AtanH3 q11EdgeS005G039082F04AtanH2 q11EdgeS005G039082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1063688cc3a9ff47 : q11EdgeS005G039082F04AtanH1 = N3.frac (448745280032418198670098104772745805438009471800936499840541487901582433700570527927871) (((693 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanH1_exact : hsum (-q11EdgeS005G039082F04AtanDown ^ 2) 1 5 = q11EdgeS005G039082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge8 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (-49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F04AtanH1 = N3.frac (448745280032418198670098104772745805438009471800936499840541487901582433700570527927871) (((693 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1063688cc3a9ff47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F04AtanH2 = N3.frac (1140300673924755511243544981288083744088556231605620651527334578757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_47aa020056f23066
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-49259252327505025 : Int) * (1140300673924755511243544981288083744088556231605620651527334578757 : Int) * (((693 * 2 ^ 280 : Nat) : Int) : Int) = (-11234071725216712297595703487061996386508020107729568627178748104456181832635150785 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH2) = N3.frac (-11234071725216712297595703487061996386508020107729568627178748104456181832635150785) (((693 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 280 : Nat) : Int) + (-11234071725216712297595703487061996386508020107729568627178748104456181832635150785 : Int) * 3) * (((693 * 2 ^ 280 : Nat) : Int) : Int) = (448745280032418198670098104772745805438009471800936499840541487901582433700570527927871 : Int) * 3 * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH2)) = N3.frac (448745280032418198670098104772745805438009471800936499840541487901582433700570527927871) (((693 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (448745280032418198670098104772745805438009471800936499840541487901582433700570527927871 : Int) * ((693 * 2 ^ 280 : Nat) : Int) = (448745280032418198670098104772745805438009471800936499840541487901582433700570527927871 : Int) * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH2)) = q11EdgeS005G039082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F04AtanDown ^ 2) 1 4 q11EdgeS005G039082F04AtanH2 q11EdgeS005G039082F04AtanH1 q11EdgeS005G039082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_042d667320051672 : q11EdgeS005G039082F04AtanH0 = N3.frac (1589372436024139663755925554893972621437101472880340369097255019998764865093010797343855219076641328192302657) (((693 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanH0_exact : hsum (-q11EdgeS005G039082F04AtanDown ^ 2) 0 6 = q11EdgeS005G039082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge8 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (-49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F04AtanH0 = N3.frac (1589372436024139663755925554893972621437101472880340369097255019998764865093010797343855219076641328192302657) (((693 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_042d667320051672
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F04AtanH1 = N3.frac (448745280032418198670098104772745805438009471800936499840541487901582433700570527927871) (((693 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1063688cc3a9ff47
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-49259252327505025 : Int) * (448745280032418198670098104772745805438009471800936499840541487901582433700570527927871 : Int) * (((693 * 2 ^ 350 : Nat) : Int) : Int) = (-22104856979893790373325550373628534918064613278449652894045696372688036309174648667638228675772590051775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH1) = N3.frac (-22104856979893790373325550373628534918064613278449652894045696372688036309174648667638228675772590051775) (((693 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 350 : Nat) : Int) + (-22104856979893790373325550373628534918064613278449652894045696372688036309174648667638228675772590051775 : Int) * 1) * (((693 * 2 ^ 350 : Nat) : Int) : Int) = (1589372436024139663755925554893972621437101472880340369097255019998764865093010797343855219076641328192302657 : Int) * 1 * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH1)) = N3.frac (1589372436024139663755925554893972621437101472880340369097255019998764865093010797343855219076641328192302657) (((693 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1589372436024139663755925554893972621437101472880340369097255019998764865093010797343855219076641328192302657 : Int) * ((693 * 2 ^ 350 : Nat) : Int) = (1589372436024139663755925554893972621437101472880340369097255019998764865093010797343855219076641328192302657 : Int) * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082F04AtanDown ^ 2)) * q11EdgeS005G039082F04AtanH1)) = q11EdgeS005G039082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F04AtanDown ^ 2) 0 5 q11EdgeS005G039082F04AtanH1 q11EdgeS005G039082F04AtanH0 q11EdgeS005G039082F04AtanH1_exact hBridge33
theorem q11EdgeS005G039082F04AtanP0_exact : (q11EdgeS005G039082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G039082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eafcced45d869599 : q11EdgeS005G039082F04AtanP1 = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanP1_exact : (q11EdgeS005G039082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G039082F04AtanP1 = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_eafcced45d869599
  have hBridge2 : q11EdgeS005G039082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge10 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (49259252327505025 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F04AtanP0 * (q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49259252327505025 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (49259252327505025 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F04AtanP0 * (q11EdgeS005G039082F04AtanDown ^ 2)) = q11EdgeS005G039082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04AtanDown ^ 2) 0 q11EdgeS005G039082F04AtanP0 q11EdgeS005G039082F04AtanP1 q11EdgeS005G039082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f59ad56013abf1eb : q11EdgeS005G039082F04AtanP2 = N3.frac (2426473939864809222742141400250625) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanP2_exact : (q11EdgeS005G039082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G039082F04AtanP2 = N3.frac (2426473939864809222742141400250625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f59ad56013abf1eb
  have hBridge2 : q11EdgeS005G039082F04AtanP1 = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_eafcced45d869599
  have hBridge3 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge10 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49259252327505025 : Int) * (49259252327505025 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (2426473939864809222742141400250625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F04AtanP1 * (q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (2426473939864809222742141400250625) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2426473939864809222742141400250625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (2426473939864809222742141400250625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F04AtanP1 * (q11EdgeS005G039082F04AtanDown ^ 2)) = q11EdgeS005G039082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04AtanDown ^ 2) 1 q11EdgeS005G039082F04AtanP1 q11EdgeS005G039082F04AtanP2 q11EdgeS005G039082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_340be1a90b78ef3d : q11EdgeS005G039082F04AtanP3 = N3.frac (119526292069915891772252115368973987875115946890625) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanP3_exact : (q11EdgeS005G039082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G039082F04AtanP3 = N3.frac (119526292069915891772252115368973987875115946890625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_340be1a90b78ef3d
  have hBridge2 : q11EdgeS005G039082F04AtanP2 = N3.frac (2426473939864809222742141400250625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f59ad56013abf1eb
  have hBridge3 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge10 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2426473939864809222742141400250625 : Int) * (49259252327505025 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (119526292069915891772252115368973987875115946890625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F04AtanP2 * (q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (119526292069915891772252115368973987875115946890625) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119526292069915891772252115368973987875115946890625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (119526292069915891772252115368973987875115946890625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F04AtanP2 * (q11EdgeS005G039082F04AtanDown ^ 2)) = q11EdgeS005G039082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04AtanDown ^ 2) 2 q11EdgeS005G039082F04AtanP2 q11EdgeS005G039082F04AtanP3 q11EdgeS005G039082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c13b0e51f9f2225f : q11EdgeS005G039082F04AtanP4 = N3.frac (5887775780843049804129199441262086000403991080493458376812812890625) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanP4_exact : (q11EdgeS005G039082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G039082F04AtanP4 = N3.frac (5887775780843049804129199441262086000403991080493458376812812890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c13b0e51f9f2225f
  have hBridge2 : q11EdgeS005G039082F04AtanP3 = N3.frac (119526292069915891772252115368973987875115946890625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_340be1a90b78ef3d
  have hBridge3 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge10 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119526292069915891772252115368973987875115946890625 : Int) * (49259252327505025 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (5887775780843049804129199441262086000403991080493458376812812890625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F04AtanP3 * (q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (5887775780843049804129199441262086000403991080493458376812812890625) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5887775780843049804129199441262086000403991080493458376812812890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (5887775780843049804129199441262086000403991080493458376812812890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F04AtanP3 * (q11EdgeS005G039082F04AtanDown ^ 2)) = q11EdgeS005G039082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04AtanDown ^ 2) 3 q11EdgeS005G039082F04AtanP3 q11EdgeS005G039082F04AtanP4 q11EdgeS005G039082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_49e41cebaf92fb74 : q11EdgeS005G039082F04AtanP5 = N3.frac (290027432836320717049548423012966858580097805554238659451720405042685018564462890625) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanP5_exact : (q11EdgeS005G039082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G039082F04AtanP5 = N3.frac (290027432836320717049548423012966858580097805554238659451720405042685018564462890625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_49e41cebaf92fb74
  have hBridge2 : q11EdgeS005G039082F04AtanP4 = N3.frac (5887775780843049804129199441262086000403991080493458376812812890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c13b0e51f9f2225f
  have hBridge3 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge10 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5887775780843049804129199441262086000403991080493458376812812890625 : Int) * (49259252327505025 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (290027432836320717049548423012966858580097805554238659451720405042685018564462890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F04AtanP4 * (q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (290027432836320717049548423012966858580097805554238659451720405042685018564462890625) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290027432836320717049548423012966858580097805554238659451720405042685018564462890625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (290027432836320717049548423012966858580097805554238659451720405042685018564462890625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F04AtanP4 * (q11EdgeS005G039082F04AtanDown ^ 2)) = q11EdgeS005G039082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04AtanDown ^ 2) 4 q11EdgeS005G039082F04AtanP4 q11EdgeS005G039082F04AtanP5 q11EdgeS005G039082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0a66d15939459c2c : q11EdgeS005G039082F04AtanP6 = N3.frac (14286534495982838595709439600728616272017686331889638104560548285241869632606238846025195605712890625) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanP6_exact : (q11EdgeS005G039082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G039082F04AtanP6 = N3.frac (14286534495982838595709439600728616272017686331889638104560548285241869632606238846025195605712890625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_0a66d15939459c2c
  have hBridge2 : q11EdgeS005G039082F04AtanP5 = N3.frac (290027432836320717049548423012966858580097805554238659451720405042685018564462890625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_49e41cebaf92fb74
  have hBridge3 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221944255 : Int) * (221944255 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (49259252327505025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F04AtanDown ^ 2) = (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanDown) := pow_two q11EdgeS005G039082F04AtanDown
  have hBridge10 : (q11EdgeS005G039082F04AtanDown ^ 2) = N3.frac (49259252327505025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290027432836320717049548423012966858580097805554238659451720405042685018564462890625 : Int) * (49259252327505025 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (14286534495982838595709439600728616272017686331889638104560548285241869632606238846025195605712890625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F04AtanP5 * (q11EdgeS005G039082F04AtanDown ^ 2)) = N3.frac (14286534495982838595709439600728616272017686331889638104560548285241869632606238846025195605712890625) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14286534495982838595709439600728616272017686331889638104560548285241869632606238846025195605712890625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (14286534495982838595709439600728616272017686331889638104560548285241869632606238846025195605712890625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F04AtanP5 * (q11EdgeS005G039082F04AtanDown ^ 2)) = q11EdgeS005G039082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F04AtanDown ^ 2) 5 q11EdgeS005G039082F04AtanP5 q11EdgeS005G039082F04AtanP6 q11EdgeS005G039082F04AtanP5_exact hBridge19
def q11EdgeS005G039082F04AtanSeries : QI := ⟨((416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465 : Rat) / (693 * 2 ^ 455)), ((416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439 : Rat) / (693 * 2 ^ 455))⟩
def q11EdgeS005G039082F04AtanShifted : QI := ⟨((416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465 : Rat) / (693 * 2 ^ 455)), ((416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439 : Rat) / (693 * 2 ^ 455))⟩
def q11EdgeS005G039082F04AtanPositive : QI := ⟨((9618595531452430267557181836463313008157148685692666711193957934056762629129133707769676456565973158941535871183433508735666631402569129886131709855966777 : Rat) / (66089630126953125 * 2 ^ 455)), ((9618595531458022452480157159478437886558601803012608413290714028179289739479208529968658795318684735769176819859879291195457246409731211433971949048388039 : Rat) / (66089630126953125 * 2 ^ 455))⟩
def q11EdgeS005G039082F04AtanValue : QI := ⟨((1720006708793 : Rat) / 1099511627776), ((1720006708795 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b8e8ac412c71c0f0 : q11EdgeS005G039082F04AtanSeries.lo = N3.frac (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465) (((693 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45b36c4c3c3ec68d : q11EdgeS005G039082F04AtanSeries.hi = N3.frac (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439) (((693 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanSeries_exact : atser q11EdgeS005G039082F04AtanRatio = q11EdgeS005G039082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082F04AtanRatio q11EdgeS005G039082F04AtanDown q11EdgeS005G039082F04AtanUp q11EdgeS005G039082F04AtanH0 q11EdgeS005G039082F04AtanP6 q11EdgeS005G039082F04AtanSeries
    q11EdgeS005G039082F04AtanDown_exact q11EdgeS005G039082F04AtanUp_exact q11EdgeS005G039082F04AtanH0_exact q11EdgeS005G039082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F04AtanDown = N3.frac (221944255) (34359738368) := by simp only [q11EdgeS005G039082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082F04AtanUp = N3.frac (7102216161) (1099511627776) := by simp only [q11EdgeS005G039082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082F04AtanH0 = N3.frac (1589372436024139663755925554893972621437101472880340369097255019998764865093010797343855219076641328192302657) (((693 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_042d667320051672
  have hBridge7 : q11EdgeS005G039082F04AtanP6 = N3.frac (14286534495982838595709439600728616272017686331889638104560548285241869632606238846025195605712890625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_0a66d15939459c2c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 34359738368 ≤ (221944255 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (221944255 : Int) * (1589372436024139663755925554893972621437101472880340369097255019998764865093010797343855219076641328192302657 : Int) * (((693 * 2 ^ 385 : Nat) : Int) : Int) = (352752081230912839688259399116404357455254515757829847365715287958635968903243787123437925425826947487851109942385535 : Int) * 34359738368 * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanH0) = N3.frac (352752081230912839688259399116404357455254515757829847365715287958635968903243787123437925425826947487851109942385535) (((693 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (221944255 : Int) * (14286534495982838595709439600728616272017686331889638104560548285241869632606238846025195605712890625 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (3170814255242711604909977768651210195673842739754928471336302991559534250415915389033121749939221253662109375 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanP6) = N3.frac (3170814255242711604909977768651210195673842739754928471336302991559534250415915389033121749939221253662109375) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3170814255242711604909977768651210195673842739754928471336302991559534250415915389033121749939221253662109375 : Int) * 1 * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (243908788864823969608459828357785399667218672288840651641254076273810326955070414541009365379940096435546875 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanP6) / (13 : Rat)) = N3.frac (243908788864823969608459828357785399667218672288840651641254076273810326955070414541009365379940096435546875) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((352752081230912839688259399116404357455254515757829847365715287958635968903243787123437925425826947487851109942385535 : Int) * ((1 * 2 ^ 455 : Nat) : Int) - (243908788864823969608459828357785399667218672288840651641254076273810326955070414541009365379940096435546875 : Int) * ((693 * 2 ^ 385 : Nat) : Int)) * (((693 * 2 ^ 455 : Nat) : Int) : Int) = (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465 : Int) * ((693 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanH0) - ((q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanP6) / (13 : Rat))) = N3.frac (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465) (((693 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((352752081230912839688259399116404357455254515757829847365715287958635968903243787123437925425826947487851109942385535 : Int) * ((1 * 2 ^ 455 : Nat) : Int) + (243908788864823969608459828357785399667218672288840651641254076273810326955070414541009365379940096435546875 : Int) * ((693 * 2 ^ 385 : Nat) : Int)) * (((693 * 2 ^ 455 : Nat) : Int) : Int) = (416456151291843313867760365794182512976399701191721882145274484171483848958405300130389052267522372013897890112921002827127119038107556215 : Int) * ((693 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanH0) + ((q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanP6) / (13 : Rat))) = N3.frac (416456151291843313867760365794182512976399701191721882145274484171483848958405300130389052267522372013897890112921002827127119038107556215) (((693 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((7102216161 : Int) * 34359738368 - (221944255 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082F04AtanUp - q11EdgeS005G039082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((416456151291843313867760365794182512976399701191721882145274484171483848958405300130389052267522372013897890112921002827127119038107556215 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 455 : Nat) : Int)) * (((693 * 2 ^ 455 : Nat) : Int) : Int) = (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439 : Int) * ((693 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanH0) + ((q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G039082F04AtanUp - q11EdgeS005G039082F04AtanDown)) = N3.frac (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439) (((693 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082F04AtanSeries.lo = N3.frac (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465) (((693 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b8e8ac412c71c0f0
  have hBridge52 : q11EdgeS005G039082F04AtanSeries.hi = N3.frac (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439) (((693 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_45b36c4c3c3ec68d
  have hInt53 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465 : Int) * ((693 * 2 ^ 455 : Nat) : Int) = (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465 : Int) * ((693 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanH0) - ((q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanP6) / (13 : Rat))) = q11EdgeS005G039082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439 : Int) * ((693 * 2 ^ 455 : Nat) : Int) = (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439 : Int) * ((693 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanH0) + ((q11EdgeS005G039082F04AtanDown * q11EdgeS005G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G039082F04AtanUp - q11EdgeS005G039082F04AtanDown)) = q11EdgeS005G039082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b49acc19715625b0 : q11EdgeS005G039082F04AtanShifted.lo = N3.frac (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465) (((693 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39b1500603dec6a3 : q11EdgeS005G039082F04AtanShifted.hi = N3.frac (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439) (((693 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanShifted_exact : atanS q11EdgeS005G039082F04AtanReduced = q11EdgeS005G039082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082F04AtanReduced q11EdgeS005G039082F04AtanRatio q11EdgeS005G039082F04AtanIndex q11EdgeS005G039082F04AtanSeries q11EdgeS005G039082F04AtanShifted
    q11EdgeS005G039082F04AtanIndex_exact q11EdgeS005G039082F04AtanRatio_exact q11EdgeS005G039082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F04AtanSeries.lo = N3.frac (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465) (((693 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b8e8ac412c71c0f0
  have hBridge5 : q11EdgeS005G039082F04AtanSeries.hi = N3.frac (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439) (((693 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_45b36c4c3c3ec68d
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 455 : Nat) : Int) + (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465 : Int) * 1) * (((693 * 2 ^ 455 : Nat) : Int) : Int) = (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465 : Int) * 1 * ((693 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082F04AtanSeries.lo) = N3.frac (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465) (((693 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 455 : Nat) : Int) + (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439 : Int) * 1) * (((693 * 2 ^ 455 : Nat) : Int) : Int) = (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439 : Int) * 1 * ((693 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082F04AtanSeries.hi) = N3.frac (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439) (((693 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082F04AtanShifted.lo = N3.frac (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465) (((693 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b49acc19715625b0
  have hBridge17 : q11EdgeS005G039082F04AtanShifted.hi = N3.frac (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439) (((693 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_39b1500603dec6a3
  have hInt18 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465 : Int) * ((693 * 2 ^ 455 : Nat) : Int) = (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465 : Int) * ((693 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082F04AtanSeries.lo) = q11EdgeS005G039082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439 : Int) * ((693 * 2 ^ 455 : Nat) : Int) = (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439 : Int) * ((693 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082F04AtanSeries.hi) = q11EdgeS005G039082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b1acc35cead7139b : q11EdgeS005G039082F04AtanPositive.lo = N3.frac (9618595531452430267557181836463313008157148685692666711193957934056762629129133707769676456565973158941535871183433508735666631402569129886131709855966777) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94493c980b358387 : q11EdgeS005G039082F04AtanPositive.hi = N3.frac (9618595531458022452480157159478437886558601803012608413290714028179289739479208529968658795318684735769176819859879291195457246409731211433971949048388039) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F04AtanPositive_exact : atanP q11EdgeS005G039082F04AtanMagnitude = q11EdgeS005G039082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082F04AtanMagnitude q11EdgeS005G039082F04AtanReduced q11EdgeS005G039082F04AtanShifted q11EdgeS005G039082F04AtanPositive
    q11EdgeS005G039082F04AtanReduced_exact q11EdgeS005G039082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F04AtanMagnitude = N3.frac (144437418434804003850562901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 932983100370150000000000 < (144437418434804003850562901 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082F04AtanShifted.lo = N3.frac (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465) (((693 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b49acc19715625b0
  have hBridge24 : q11EdgeS005G039082F04AtanShifted.hi = N3.frac (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439) (((693 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_39b1500603dec6a3
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 455 : Nat) : Int) - (416456151350481622523330577515613208460138623508660691142938085446909335694426191436214813887599955736742394740041733698594791013128280439 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) = (9618595531452430267557181836463313008157148685692666711193957934056762629129133707769676456565973158941535871183433508735666631402569129886131709855966777 : Int) * 100000000000000000000 * ((693 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082F04AtanShifted.hi) = N3.frac (9618595531452430267557181836463313008157148685692666711193957934056762629129133707769676456565973158941535871183433508735666631402569129886131709855966777) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((693 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 455 : Nat) : Int) - (416456151291843313867760365456124931609753679314396560041383920232718769166072156955610902552021258854170295559082022410530145378439587465 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) = (9618595531458022452480157159478437886558601803012608413290714028179289739479208529968658795318684735769176819859879291195457246409731211433971949048388039 : Int) * 200000000000000000000 * ((693 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082F04AtanShifted.lo) = N3.frac (9618595531458022452480157159478437886558601803012608413290714028179289739479208529968658795318684735769176819859879291195457246409731211433971949048388039) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082F04AtanPositive.lo = N3.frac (9618595531452430267557181836463313008157148685692666711193957934056762629129133707769676456565973158941535871183433508735666631402569129886131709855966777) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b1acc35cead7139b
  have hBridge46 : q11EdgeS005G039082F04AtanPositive.hi = N3.frac (9618595531458022452480157159478437886558601803012608413290714028179289739479208529968658795318684735769176819859879291195457246409731211433971949048388039) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_94493c980b358387
  have hInt47 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (9618595531452430267557181836463313008157148685692666711193957934056762629129133707769676456565973158941535871183433508735666631402569129886131709855966777 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) = (9618595531452430267557181836463313008157148685692666711193957934056762629129133707769676456565973158941535871183433508735666631402569129886131709855966777 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082F04AtanShifted.hi) = q11EdgeS005G039082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (9618595531458022452480157159478437886558601803012608413290714028179289739479208529968658795318684735769176819859879291195457246409731211433971949048388039 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) = (9618595531458022452480157159478437886558601803012608413290714028179289739479208529968658795318684735769176819859879291195457246409731211433971949048388039 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082F04AtanShifted.lo) = q11EdgeS005G039082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082F04AtanValue_exact : atanI q11EdgeS005G039082F04AtanArgument = q11EdgeS005G039082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082F04AtanArgument q11EdgeS005G039082F04AtanMagnitude q11EdgeS005G039082F04AtanPositive q11EdgeS005G039082F04AtanValue
    q11EdgeS005G039082F04AtanMagnitude_exact q11EdgeS005G039082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F04AtanArgument = N3.frac (144437418434804003850562901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 932983100370150000000000 ≤ (144437418434804003850562901 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G039082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082F04AtanPositive.lo = N3.frac (9618595531452430267557181836463313008157148685692666711193957934056762629129133707769676456565973158941535871183433508735666631402569129886131709855966777) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b1acc35cead7139b
  have hBridge10 : q11EdgeS005G039082F04AtanPositive.hi = N3.frac (9618595531458022452480157159478437886558601803012608413290714028179289739479208529968658795318684735769176819859879291195457246409731211433971949048388039) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_94493c980b358387
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1720006708793 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) ≤ (9618595531452430267557181836463313008157148685692666711193957934056762629129133707769676456565973158941535871183433508735666631402569129886131709855966777 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2855347172901496216119534837645653169312716528311630045555725455154090745081852356778683982404510812898964569533789650946556193701042631664173485446397952 rfl
  have hInt13 : (9618595531452430267557181836463313008157148685692666711193957934056762629129133707769676456565973158941535871183433508735666631402569129886131709855966777 : Int) * 1099511627776 < ((1720006708793 : Int)+1) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3293325140780822816481556457110049251427926330041780791542330062816893467107903024874763260572029115489810179894218909941376898689459768335826514553602047 rfl
  have hBridge14 : (rdn q11EdgeS005G039082F04AtanPositive.lo) = N3.frac (1720006708793) 1099511627776 := root129_rdn_cert (1720006708793 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1720006708795 : Int)-1) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) < (9618595531458022452480157159478437886558601803012608413290714028179289739479208529968658795318684735769176819859879291195457246409731211433971949048388039 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2855347206704179772957794861985732576770673127786584506365319428883451492288948027794588111027152553821964842680149464711537282240815243316466949778571263 rfl
  have hInt17 : (9618595531458022452480157159478437886558601803012608413290714028179289739479208529968658795318684735769176819859879291195457246409731211433971949048388039 : Int) * 1099511627776 ≤ (1720006708795 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3293325106978139259643296432769969843969969730566826330732736089087532719900807353858859131949387374566809906747859096176395810149687156683533050221428736 rfl
  have hBridge18 : (rup q11EdgeS005G039082F04AtanPositive.hi) = N3.frac (1720006708795) 1099511627776 := root129_rup_cert (1720006708795 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G039082F04AtanValue.lo = N3.frac (1720006708793) (1099511627776) := by simp only [q11EdgeS005G039082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G039082F04AtanValue.hi = N3.frac (1720006708795) (1099511627776) := by simp only [q11EdgeS005G039082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1720006708793 : Int) * 1099511627776 = (1720006708793 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G039082F04AtanPositive.lo) = q11EdgeS005G039082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1720006708795 : Int) * 1099511627776 = (1720006708795 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G039082F04AtanPositive.hi) = q11EdgeS005G039082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G039082F04 : EV := ⟨⟨((2297523087585 : Rat) / 1099511627776), ((1148761543795 : Rat) / 549755813888)⟩, ⟨((202068141759 : Rat) / 137438953472), ((1616545134073 : Rat) / 1099511627776)⟩, ⟨((1720006708793 : Rat) / 1099511627776), ((1720006708795 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G039082F04AtU_exact : edge q11EdgeS005G039082F04U q11EdgeS005G039082Y = q11EdgeS005G039082F04 := by
  refine q11Edge082_exact q11EdgeS005G039082F04U q11EdgeS005G039082Y q11EdgeS005G039082F04LogArgument q11EdgeS005G039082F04AtanArgument q11EdgeS005G039082F04LogValue q11EdgeS005G039082F04AtanValue q11EdgeS005G039082F04
    q11EdgeS005G039082F04LogArgument_exact q11EdgeS005G039082F04AtanArgument_exact q11EdgeS005G039082F04LogValue_exact q11EdgeS005G039082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F04U = N3.frac (144437418434804003850562901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (33202592173158307014245000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 33202592173158307014245000 ≤ (144437418434804003850562901 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G039082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082F04LogValue.lo = N3.frac (202068141759) (68719476736) := by simp only [q11EdgeS005G039082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082F04LogValue.hi = N3.frac (1616545134073) (549755813888) := by simp only [q11EdgeS005G039082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (202068141759 : Int) * (137438953472 : Int) = (202068141759 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.lo) = N3.frac (202068141759) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1616545134073 : Int) * (1099511627776 : Int) = (1616545134073 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.hi) = N3.frac (1616545134073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082F04AtanValue.lo = N3.frac (1720006708793) (1099511627776) := by simp only [q11EdgeS005G039082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082F04AtanValue.hi = N3.frac (1720006708795) (1099511627776) := by simp only [q11EdgeS005G039082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((202068141759 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (64629188287 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.lo) - (1 : Rat)) = N3.frac (64629188287) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4563329520836495925021109796208640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (144437418434804003850562901 : Int) * (64629188287 : Int) * (4563329520836495925021109796208640000 : Int) = (9334873111711152798799502739665940587 : Int) * 33202592173158307014245000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.lo) - (1 : Rat))) = N3.frac (9334873111711152798799502739665940587) (4563329520836495925021109796208640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (1720006708793 : Int) * (57041619010456199062763872452608 : Int) = (2507401862229923252437076484375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082F04AtanValue.lo) = N3.frac (2507401862229923252437076484375) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4563329520836495925021109796208640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4563329520836495925021109796208640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((9334873111711152798799502739665940587 : Int) * 57041619010456199062763872452608 + (2507401862229923252437076484375 : Int) * 4563329520836495925021109796208640000) * (4563329520836495925021109796208640000 : Int) = (9535465260689546658994468858415940587 : Int) * 4563329520836495925021109796208640000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F04AtanValue.lo)) = N3.frac (9535465260689546658994468858415940587) (4563329520836495925021109796208640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1616545134073 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (517033506297 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.hi) - (1 : Rat)) = N3.frac (517033506297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (144437418434804003850562901 : Int) * (517033506297 : Int) * (36506636166691967400168878369669120000 : Int) = (74678984893833659808830825921178087597 : Int) * 33202592173158307014245000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.hi) - (1 : Rat))) = N3.frac (74678984893833659808830825921178087597) (36506636166691967400168878369669120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (1720006708795 : Int) * (57041619010456199062763872452608 : Int) = (2507401862232838824625733203125 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082F04AtanValue.hi) = N3.frac (2507401862232838824625733203125) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((74678984893833659808830825921178087597 : Int) * 57041619010456199062763872452608 + (2507401862232838824625733203125 : Int) * 36506636166691967400168878369669120000) * (36506636166691967400168878369669120000 : Int) = (76283722085662676656591295171178087597 : Int) * 36506636166691967400168878369669120000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F04AtanValue.hi)) = N3.frac (76283722085662676656591295171178087597) (36506636166691967400168878369669120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4563329520836495925021109796208640000 : Nat) := by decide +kernel
  have hInt79 : (2297523087585 : Int) * 4563329520836495925021109796208640000 ≤ (9535465260689546658994468858415940587 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (9535465260689546658994468858415940587 : Int) * 1099511627776 < ((2297523087585 : Int)+1) * 4563329520836495925021109796208640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F04AtanValue.lo))) = N3.frac (2297523087585) 1099511627776 := root129_rdn_cert (2297523087585 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (36506636166691967400168878369669120000 : Nat) := by decide +kernel
  have hInt83 : ((2297523087590 : Int)-1) * 36506636166691967400168878369669120000 < (76283722085662676656591295171178087597 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (76283722085662676656591295171178087597 : Int) * 1099511627776 ≤ (2297523087590 : Int) * 36506636166691967400168878369669120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F04AtanValue.hi))) = N3.frac (2297523087590) 1099511627776 := root129_rup_cert (2297523087590 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082F04.g.lo = N3.frac (2297523087585) (1099511627776) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2297523087585 : Int) * 1099511627776 = (2297523087585 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F04AtanValue.lo))) = q11EdgeS005G039082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082F04.g.hi = N3.frac (1148761543795) (549755813888) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2297523087590 : Int) * 549755813888 = (1148761543795 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F04AtanValue.hi))) = q11EdgeS005G039082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082F04.l.lo = N3.frac (202068141759) (137438953472) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (202068141759 : Int) * 137438953472 = (202068141759 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.lo) = q11EdgeS005G039082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082F04.l.hi = N3.frac (1616545134073) (1099511627776) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1616545134073 : Int) * 1099511627776 = (1616545134073 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F04LogValue.hi) = q11EdgeS005G039082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082F04.a.lo = N3.frac (1720006708793) (1099511627776) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1720006708793 : Int) * 1099511627776 = (1720006708793 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082F04AtanValue.lo = q11EdgeS005G039082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082F04.a.hi = N3.frac (1720006708795) (1099511627776) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1720006708795 : Int) * 1099511627776 = (1720006708795 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082F04AtanValue.hi = q11EdgeS005G039082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082F04_exact : edge (q11EdgeS005G039082X + frequencyEdge 4) q11EdgeS005G039082Y = q11EdgeS005G039082F04 := by
  rw [q11EdgeS005G039082F04U_exact]
  exact q11EdgeS005G039082F04AtU_exact

end Li2Lean.P0.Q11Data
end
