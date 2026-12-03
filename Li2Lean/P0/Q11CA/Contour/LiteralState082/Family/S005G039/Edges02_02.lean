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

def q11EdgeS005G039082P02U : Rat := ((-21575542430987531220662099 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082P02LogArgument : Rat := ((466374488656919645794731848269003515266899935085801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082P02AtanArgument : Rat := ((-21575542430987531220662099 : Rat) / 932983100370150000000000)
theorem q11EdgeS005G039082P02U_exact : q11EdgeS005G039082X - pinnedEdge 2 = q11EdgeS005G039082P02U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 32 - (16 : Int) * 33202592173158307014245000) * (33202592173158307014245000 : Int) = (-21575542430987531220662099 : Int) * 33202592173158307014245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X - pinnedEdge 2) = N3.frac (-21575542430987531220662099) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082P02U = N3.frac (-21575542430987531220662099) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-21575542430987531220662099 : Int) * 33202592173158307014245000 = (-21575542430987531220662099 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X - pinnedEdge 2) = q11EdgeS005G039082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082P02LogArgument_exact : q11EdgeS005G039082P02U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082P02LogArgument := by
  have hBridge1 : q11EdgeS005G039082P02U = N3.frac (-21575542430987531220662099) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-21575542430987531220662099 : Int) * (-21575542430987531220662099 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (465504031191343348405664837246503515266899935085801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P02U * q11EdgeS005G039082P02U) = N3.frac (465504031191343348405664837246503515266899935085801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02U ^ 2) = (q11EdgeS005G039082P02U * q11EdgeS005G039082P02U) := pow_two q11EdgeS005G039082P02U
  have hBridge8 : (q11EdgeS005G039082P02U ^ 2) = N3.frac (465504031191343348405664837246503515266899935085801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((465504031191343348405664837246503515266899935085801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (466374488656919645794731848269003515266899935085801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082P02U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (466374488656919645794731848269003515266899935085801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082P02LogArgument = N3.frac (466374488656919645794731848269003515266899935085801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (466374488656919645794731848269003515266899935085801 : Int) * 1102412127017073268393229134119529166632920025000000 = (466374488656919645794731848269003515266899935085801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082P02U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082P02AtanArgument_exact : q11EdgeS005G039082P02U / q11EdgeS005G039082Y = q11EdgeS005G039082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G039082P02U = N3.frac (-21575542430987531220662099) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-21575542430987531220662099 : Int) * 6640518434631661402849 * (932983100370150000000000 : Int) = (-21575542430987531220662099 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P02U / q11EdgeS005G039082Y) = N3.frac (-21575542430987531220662099) (932983100370150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082P02AtanArgument = N3.frac (-21575542430987531220662099) (932983100370150000000000) := by simp only [q11EdgeS005G039082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-21575542430987531220662099 : Int) * 932983100370150000000000 = (-21575542430987531220662099 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P02U / q11EdgeS005G039082Y) = q11EdgeS005G039082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082P02LogK : Int := -1
def q11EdgeS005G039082P02LogDown : Rat := ((465147434983 : Rat) / 549755813888)
def q11EdgeS005G039082P02LogUp : Rat := ((930294869967 : Rat) / 1099511627776)
def q11EdgeS005G039082P02LogY : Rat := ((-84608378905 : Rat) / 1014903248871)
theorem q11EdgeS005G039082P02LogK_exact : logRed q11EdgeS005G039082P02LogArgument = q11EdgeS005G039082P02LogK := by
  have hBridge1 : q11EdgeS005G039082P02LogArgument = N3.frac (466374488656919645794731848269003515266899935085801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (382297014081484887714931889112839275872321014554201 : Int) * 466374488656919645794731848269003515266899935085801 + (-161730418314382763522838894086631204886646162787468 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082P02LogArgument.num = (466374488656919645794731848269003515266899935085801 : Int) ∧ q11EdgeS005G039082P02LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (382297014081484887714931889112839275872321014554201) (-161730418314382763522838894086631204886646162787468) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 168 ≤ 466374488656919645794731848269003515266899935085801 := by decide +kernel
  have hInt6 : (466374488656919645794731848269003515266899935085801 : Nat) < 2 ^ (168 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 466374488656919645794731848269003515266899935085801 = 168 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 169 ≤ 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hInt9 : (1102412127017073268393229134119529166632920025000000 : Nat) < 2 ^ (169 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1102412127017073268393229134119529166632920025000000 = 169 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (551206063508536634196614567059764583316460012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (466374488656919645794731848269003515266899935085801 : Int) * 2 * (551206063508536634196614567059764583316460012500000 : Int) = (466374488656919645794731848269003515266899935085801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082P02LogArgument / pow2z (-1 : Int)) = N3.frac (466374488656919645794731848269003515266899935085801) (551206063508536634196614567059764583316460012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (551206063508536634196614567059764583316460012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (466374488656919645794731848269003515266899935085801 : Int) * 3 ≤ (4 : Int) * 551206063508536634196614567059764583316460012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (551206063508536634196614567059764583316460012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 551206063508536634196614567059764583316460012500000 ≤ (466374488656919645794731848269003515266899935085801 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (168 : Int) - 169 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 466374488656919645794731848269003515266899935085801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G039082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G039082P02LogDown_exact : rdn (q11EdgeS005G039082P02LogArgument / pow2z q11EdgeS005G039082P02LogK) = q11EdgeS005G039082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G039082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G039082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G039082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G039082P02LogArgument = N3.frac (466374488656919645794731848269003515266899935085801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (551206063508536634196614567059764583316460012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (466374488656919645794731848269003515266899935085801 : Int) * 2 * (551206063508536634196614567059764583316460012500000 : Int) = (466374488656919645794731848269003515266899935085801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P02LogArgument / pow2z q11EdgeS005G039082P02LogK) = N3.frac (466374488656919645794731848269003515266899935085801) (551206063508536634196614567059764583316460012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (551206063508536634196614567059764583316460012500000 : Nat) := by decide +kernel
  have hInt18 : (930294869966 : Int) * 551206063508536634196614567059764583316460012500000 ≤ (466374488656919645794731848269003515266899935085801 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (466374488656919645794731848269003515266899935085801 : Int) * 1099511627776 < ((930294869966 : Int)+1) * 551206063508536634196614567059764583316460012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G039082P02LogArgument / pow2z q11EdgeS005G039082P02LogK)) = N3.frac (930294869966) 1099511627776 := root129_rdn_cert (930294869966 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P02LogDown = N3.frac (465147434983) (549755813888) := by simp only [q11EdgeS005G039082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (930294869966 : Int) * 549755813888 = (465147434983 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G039082P02LogArgument / pow2z q11EdgeS005G039082P02LogK)) = q11EdgeS005G039082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G039082P02LogUp_exact : rup (q11EdgeS005G039082P02LogArgument / pow2z q11EdgeS005G039082P02LogK) = q11EdgeS005G039082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G039082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G039082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G039082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G039082P02LogArgument = N3.frac (466374488656919645794731848269003515266899935085801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (551206063508536634196614567059764583316460012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (466374488656919645794731848269003515266899935085801 : Int) * 2 * (551206063508536634196614567059764583316460012500000 : Int) = (466374488656919645794731848269003515266899935085801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082P02LogArgument / pow2z q11EdgeS005G039082P02LogK) = N3.frac (466374488656919645794731848269003515266899935085801) (551206063508536634196614567059764583316460012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (551206063508536634196614567059764583316460012500000 : Nat) := by decide +kernel
  have hInt25 : ((930294869967 : Int)-1) * 551206063508536634196614567059764583316460012500000 < (466374488656919645794731848269003515266899935085801 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (466374488656919645794731848269003515266899935085801 : Int) * 1099511627776 ≤ (930294869967 : Int) * 551206063508536634196614567059764583316460012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G039082P02LogArgument / pow2z q11EdgeS005G039082P02LogK)) = N3.frac (930294869967) 1099511627776 := root129_rup_cert (930294869967 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G039082P02LogUp = N3.frac (930294869967) (1099511627776) := by simp only [q11EdgeS005G039082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (930294869967 : Int) * 1099511627776 = (930294869967 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G039082P02LogArgument / pow2z q11EdgeS005G039082P02LogK)) = q11EdgeS005G039082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G039082P02LogY_exact : logCoordinate q11EdgeS005G039082P02LogDown = q11EdgeS005G039082P02LogY := by
  have hBridge1 : q11EdgeS005G039082P02LogDown = N3.frac (465147434983) (549755813888) := by simp only [q11EdgeS005G039082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((465147434983 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-84608378905 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082P02LogDown - (1 : Rat)) = N3.frac (-84608378905) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((465147434983 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1014903248871 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P02LogDown + (1 : Rat)) = N3.frac (1014903248871) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-84608378905 : Int) * 549755813888 * (1014903248871 : Int) = (-84608378905 : Int) * 549755813888 * (1014903248871 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082P02LogDown - (1 : Rat)) / (q11EdgeS005G039082P02LogDown + (1 : Rat))) = N3.frac (-84608378905) (1014903248871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082P02LogDown = ((q11EdgeS005G039082P02LogDown - (1 : Rat)) / (q11EdgeS005G039082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082P02LogDown = N3.frac (-84608378905) (1014903248871) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-84608378905 : Int) * 1014903248871 = (-84608378905 : Int) * 1014903248871 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082P02LogDown = q11EdgeS005G039082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082P02LogH0 : Rat := ((29828062163877184233901790701575872792920337372345691395415323051117875230227897609869518106506742057633067700955714794484 : Rat) / 29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159)
def q11EdgeS005G039082P02LogH1 : Rat := ((9670781501826303308519201694418343884716048867536434246890117227157692082941613603299403680152453 : Rat) / 28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799)
def q11EdgeS005G039082P02LogH2 : Rat := ((28188994238441564690212733641877545031517581981589369046423589146383570464 : Rat) / 140244982093857709847064982098977422487979826392114985040164693362192279195)
def q11EdgeS005G039082P02LogH3 : Rat := ((3911330545095927202530846545427765515592611552797 : Rat) / 27231279106574567278042982917505755245820052091279)
def q11EdgeS005G039082P02LogH4 : Rat := ((422027475936533667833788 : Rat) / 3776771550086006863507017)
def q11EdgeS005G039082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P02LogP1 : Rat := ((7158577780932048999025 : Rat) / 1030028604568910962774641)
def q11EdgeS005G039082P02LogP2 : Rat := ((51245235845654018909451928665583504450950625 : Rat) / 1060958926230177945897778555227496957629352678881)
def q11EdgeS005G039082P02LogP3 : Rat := ((366843006703321440107644286244614217921219053293172662240948140625 : Rat) / 1092818042289800336470636224147876019386855790068428454858426182043056721)
def q11EdgeS005G039082P02LogP4 : Rat := ((2626074196876703570549335309049806330327969763527897080551156075318610440336466187890625 : Rat) / 1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161)
def q11EdgeS005G039082P02LogP5 : Rat := ((18798956396840545406345446481405527953768105475754951169017018460678735933975900945224650989941714607431640625 : Rat) / 1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201)
def q11EdgeS005G039082P02LogP6 : Rat := ((134573791567133139041335435204488130855373957735846941349158276437734668424912993711330720649320948992791715890019193970644775390625 : Rat) / 1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841)
theorem q11EdgeS005G039082P02LogH6_exact : hsum (q11EdgeS005G039082P02LogY ^ 2) 6 0 = q11EdgeS005G039082P02LogH6 := by
  have hBridge1 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge8 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082P02LogH5_exact : hsum (q11EdgeS005G039082P02LogY ^ 2) 5 1 = q11EdgeS005G039082P02LogH5 := by
  have hBridge1 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge8 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7158577780932048999025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1030028604568910962774641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH6)) = q11EdgeS005G039082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 5 0 q11EdgeS005G039082P02LogH6 q11EdgeS005G039082P02LogH5 q11EdgeS005G039082P02LogH6_exact hBridge32
theorem q11EdgeS005G039082P02LogH4_exact : hsum (q11EdgeS005G039082P02LogY ^ 2) 4 2 = q11EdgeS005G039082P02LogH4 := by
  have hBridge1 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge8 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P02LogH4 = N3.frac (422027475936533667833788) (3776771550086006863507017) := by simp only [q11EdgeS005G039082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11330314650258020590521051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7158577780932048999025 : Int) * (1 : Int) * (11330314650258020590521051 : Int) = (7158577780932048999025 : Int) * 1030028604568910962774641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH5) = N3.frac (7158577780932048999025) (11330314650258020590521051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11330314650258020590521051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3776771550086006863507017 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11330314650258020590521051 + (7158577780932048999025 : Int) * 9) * (3776771550086006863507017 : Int) = (422027475936533667833788 : Int) * 9 * 11330314650258020590521051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH5)) = N3.frac (422027475936533667833788) (3776771550086006863507017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3776771550086006863507017 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3776771550086006863507017 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (422027475936533667833788 : Int) * 3776771550086006863507017 = (422027475936533667833788 : Int) * 3776771550086006863507017 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH5)) = q11EdgeS005G039082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 4 1 q11EdgeS005G039082P02LogH5 q11EdgeS005G039082P02LogH4 q11EdgeS005G039082P02LogH5_exact hBridge32
theorem q11EdgeS005G039082P02LogH3_exact : hsum (q11EdgeS005G039082P02LogY ^ 2) 3 3 = q11EdgeS005G039082P02LogH3 := by
  have hBridge1 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge8 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P02LogH3 = N3.frac (3911330545095927202530846545427765515592611552797) (27231279106574567278042982917505755245820052091279) := by simp only [q11EdgeS005G039082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P02LogH4 = N3.frac (422027475936533667833788) (3776771550086006863507017) := by simp only [q11EdgeS005G039082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3776771550086006863507017 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3890182729510652468291854702500822177974293155897 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7158577780932048999025 : Int) * (422027475936533667833788 : Int) * (3890182729510652468291854702500822177974293155897 : Int) = (3021116512182104891284548989563333945474056700 : Int) * 1030028604568910962774641 * 3776771550086006863507017 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH4) = N3.frac (3021116512182104891284548989563333945474056700) (3890182729510652468291854702500822177974293155897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3890182729510652468291854702500822177974293155897 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27231279106574567278042982917505755245820052091279 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3890182729510652468291854702500822177974293155897 + (3021116512182104891284548989563333945474056700 : Int) * 7) * (27231279106574567278042982917505755245820052091279 : Int) = (3911330545095927202530846545427765515592611552797 : Int) * 7 * 3890182729510652468291854702500822177974293155897 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH4)) = N3.frac (3911330545095927202530846545427765515592611552797) (27231279106574567278042982917505755245820052091279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27231279106574567278042982917505755245820052091279 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27231279106574567278042982917505755245820052091279 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3911330545095927202530846545427765515592611552797 : Int) * 27231279106574567278042982917505755245820052091279 = (3911330545095927202530846545427765515592611552797 : Int) * 27231279106574567278042982917505755245820052091279 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH4)) = q11EdgeS005G039082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 3 2 q11EdgeS005G039082P02LogH4 q11EdgeS005G039082P02LogH3 q11EdgeS005G039082P02LogH4_exact hBridge32
theorem q11EdgeS005G039082P02LogH2_exact : hsum (q11EdgeS005G039082P02LogY ^ 2) 2 4 = q11EdgeS005G039082P02LogH2 := by
  have hBridge1 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge8 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P02LogH2 = N3.frac (28188994238441564690212733641877545031517581981589369046423589146383570464) (140244982093857709847064982098977422487979826392114985040164693362192279195) := by simp only [q11EdgeS005G039082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P02LogH3 = N3.frac (3911330545095927202530846545427765515592611552797) (27231279106574567278042982917505755245820052091279) := by simp only [q11EdgeS005G039082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27231279106574567278042982917505755245820052091279 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28048996418771541969412996419795484497595965278422997008032938672438455839 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7158577780932048999025 : Int) * (3911330545095927202530846545427765515592611552797 : Int) * (28048996418771541969412996419795484497595965278422997008032938672438455839 : Int) = (27999563934004544159947444416412106784323340633274407678130094789022925 : Int) * 1030028604568910962774641 * 27231279106574567278042982917505755245820052091279 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH3) = N3.frac (27999563934004544159947444416412106784323340633274407678130094789022925) (28048996418771541969412996419795484497595965278422997008032938672438455839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28048996418771541969412996419795484497595965278422997008032938672438455839 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (140244982093857709847064982098977422487979826392114985040164693362192279195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 28048996418771541969412996419795484497595965278422997008032938672438455839 + (27999563934004544159947444416412106784323340633274407678130094789022925 : Int) * 5) * (140244982093857709847064982098977422487979826392114985040164693362192279195 : Int) = (28188994238441564690212733641877545031517581981589369046423589146383570464 : Int) * 5 * 28048996418771541969412996419795484497595965278422997008032938672438455839 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH3)) = N3.frac (28188994238441564690212733641877545031517581981589369046423589146383570464) (140244982093857709847064982098977422487979826392114985040164693362192279195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140244982093857709847064982098977422487979826392114985040164693362192279195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (140244982093857709847064982098977422487979826392114985040164693362192279195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28188994238441564690212733641877545031517581981589369046423589146383570464 : Int) * 140244982093857709847064982098977422487979826392114985040164693362192279195 = (28188994238441564690212733641877545031517581981589369046423589146383570464 : Int) * 140244982093857709847064982098977422487979826392114985040164693362192279195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH3)) = q11EdgeS005G039082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 2 3 q11EdgeS005G039082P02LogH3 q11EdgeS005G039082P02LogH2 q11EdgeS005G039082P02LogH3_exact hBridge32
theorem q11EdgeS005G039082P02LogH1_exact : hsum (q11EdgeS005G039082P02LogY ^ 2) 1 5 = q11EdgeS005G039082P02LogH1 := by
  have hBridge1 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge8 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P02LogH1 = N3.frac (9670781501826303308519201694418343884716048867536434246890117227157692082941613603299403680152453) (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799) := by simp only [q11EdgeS005G039082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P02LogH2 = N3.frac (28188994238441564690212733641877545031517581981589369046423589146383570464) (140244982093857709847064982098977422487979826392114985040164693362192279195) := by simp only [q11EdgeS005G039082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (140244982093857709847064982098977422487979826392114985040164693362192279195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7158577780932048999025 : Int) * (28188994238441564690212733641877545031517581981589369046423589146383570464 : Int) * (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 : Int) = (40358621564425866136650082213454126789758414144196870140515288225890203980137870193935350959520 : Int) * 1030028604568910962774641 * 140244982093857709847064982098977422487979826392114985040164693362192279195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH2) = N3.frac (40358621564425866136650082213454126789758414144196870140515288225890203980137870193935350959520) (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 + (40358621564425866136650082213454126789758414144196870140515288225890203980137870193935350959520 : Int) * 3) * (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 : Int) = (9670781501826303308519201694418343884716048867536434246890117227157692082941613603299403680152453 : Int) * 3 * 28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH2)) = N3.frac (9670781501826303308519201694418343884716048867536434246890117227157692082941613603299403680152453) (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9670781501826303308519201694418343884716048867536434246890117227157692082941613603299403680152453 : Int) * 28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 = (9670781501826303308519201694418343884716048867536434246890117227157692082941613603299403680152453 : Int) * 28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH2)) = q11EdgeS005G039082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 1 4 q11EdgeS005G039082P02LogH2 q11EdgeS005G039082P02LogH1 q11EdgeS005G039082P02LogH2_exact hBridge32
theorem q11EdgeS005G039082P02LogH0_exact : hsum (q11EdgeS005G039082P02LogY ^ 2) 0 6 = q11EdgeS005G039082P02LogH0 := by
  have hBridge1 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge8 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P02LogH0 = N3.frac (29828062163877184233901790701575872792920337372345691395415323051117875230227897609869518106506742057633067700955714794484) (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159) := by simp only [q11EdgeS005G039082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P02LogH1 = N3.frac (9670781501826303308519201694418343884716048867536434246890117227157692082941613603299403680152453) (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799) := by simp only [q11EdgeS005G039082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7158577780932048999025 : Int) * (9670781501826303308519201694418343884716048867536434246890117227157692082941613603299403680152453 : Int) * (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 : Int) = (69229041583222446502472734161122874251801890379888304883558945641457930581764987629659744108463109695759835078048358325 : Int) * 1030028604568910962774641 * 28891268640785632327147654836614669273778871360176712130248805816795405636884427199316404987578799 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH1) = N3.frac (69229041583222446502472734161122874251801890379888304883558945641457930581764987629659744108463109695759835078048358325) (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 + (69229041583222446502472734161122874251801890379888304883558945641457930581764987629659744108463109695759835078048358325 : Int) * 1) * (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 : Int) = (29828062163877184233901790701575872792920337372345691395415323051117875230227897609869518106506742057633067700955714794484 : Int) * 1 * 29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH1)) = N3.frac (29828062163877184233901790701575872792920337372345691395415323051117875230227897609869518106506742057633067700955714794484) (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29828062163877184233901790701575872792920337372345691395415323051117875230227897609869518106506742057633067700955714794484 : Int) * 29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 = (29828062163877184233901790701575872792920337372345691395415323051117875230227897609869518106506742057633067700955714794484 : Int) * 29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P02LogY ^ 2) * q11EdgeS005G039082P02LogH1)) = q11EdgeS005G039082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 0 5 q11EdgeS005G039082P02LogH1 q11EdgeS005G039082P02LogH0 q11EdgeS005G039082P02LogH1_exact hBridge32
theorem q11EdgeS005G039082P02LogP0_exact : (q11EdgeS005G039082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P02LogP0 := by
  have hBridge1 : q11EdgeS005G039082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082P02LogP1_exact : (q11EdgeS005G039082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P02LogP1 := by
  have hBridge1 : q11EdgeS005G039082P02LogP1 = N3.frac (7158577780932048999025) (1030028604568910962774641) := by simp only [q11EdgeS005G039082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge10 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7158577780932048999025 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1 * 1030028604568910962774641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P02LogP0 * (q11EdgeS005G039082P02LogY ^ 2)) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7158577780932048999025 : Int) * 1030028604568910962774641 = (7158577780932048999025 : Int) * 1030028604568910962774641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P02LogP0 * (q11EdgeS005G039082P02LogY ^ 2)) = q11EdgeS005G039082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 0 q11EdgeS005G039082P02LogP0 q11EdgeS005G039082P02LogP1 q11EdgeS005G039082P02LogP0_exact hBridge19
theorem q11EdgeS005G039082P02LogP2_exact : (q11EdgeS005G039082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P02LogP2 := by
  have hBridge1 : q11EdgeS005G039082P02LogP2 = N3.frac (51245235845654018909451928665583504450950625) (1060958926230177945897778555227496957629352678881) := by simp only [q11EdgeS005G039082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P02LogP1 = N3.frac (7158577780932048999025) (1030028604568910962774641) := by simp only [q11EdgeS005G039082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge10 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge9.trans hBridge8
  have hInt11 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1060958926230177945897778555227496957629352678881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7158577780932048999025 : Int) * (7158577780932048999025 : Int) * (1060958926230177945897778555227496957629352678881 : Int) = (51245235845654018909451928665583504450950625 : Int) * 1030028604568910962774641 * 1030028604568910962774641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P02LogP1 * (q11EdgeS005G039082P02LogY ^ 2)) = N3.frac (51245235845654018909451928665583504450950625) (1060958926230177945897778555227496957629352678881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1060958926230177945897778555227496957629352678881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1060958926230177945897778555227496957629352678881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (51245235845654018909451928665583504450950625 : Int) * 1060958926230177945897778555227496957629352678881 = (51245235845654018909451928665583504450950625 : Int) * 1060958926230177945897778555227496957629352678881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P02LogP1 * (q11EdgeS005G039082P02LogY ^ 2)) = q11EdgeS005G039082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 1 q11EdgeS005G039082P02LogP1 q11EdgeS005G039082P02LogP2 q11EdgeS005G039082P02LogP1_exact hBridge19
theorem q11EdgeS005G039082P02LogP3_exact : (q11EdgeS005G039082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P02LogP3 := by
  have hBridge1 : q11EdgeS005G039082P02LogP3 = N3.frac (366843006703321440107644286244614217921219053293172662240948140625) (1092818042289800336470636224147876019386855790068428454858426182043056721) := by simp only [q11EdgeS005G039082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P02LogP2 = N3.frac (51245235845654018909451928665583504450950625) (1060958926230177945897778555227496957629352678881) := by simp only [q11EdgeS005G039082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge10 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge9.trans hBridge8
  have hInt11 : (1060958926230177945897778555227496957629352678881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1092818042289800336470636224147876019386855790068428454858426182043056721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (51245235845654018909451928665583504450950625 : Int) * (7158577780932048999025 : Int) * (1092818042289800336470636224147876019386855790068428454858426182043056721 : Int) = (366843006703321440107644286244614217921219053293172662240948140625 : Int) * 1060958926230177945897778555227496957629352678881 * 1030028604568910962774641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P02LogP2 * (q11EdgeS005G039082P02LogY ^ 2)) = N3.frac (366843006703321440107644286244614217921219053293172662240948140625) (1092818042289800336470636224147876019386855790068428454858426182043056721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1092818042289800336470636224147876019386855790068428454858426182043056721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1092818042289800336470636224147876019386855790068428454858426182043056721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (366843006703321440107644286244614217921219053293172662240948140625 : Int) * 1092818042289800336470636224147876019386855790068428454858426182043056721 = (366843006703321440107644286244614217921219053293172662240948140625 : Int) * 1092818042289800336470636224147876019386855790068428454858426182043056721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P02LogP2 * (q11EdgeS005G039082P02LogY ^ 2)) = q11EdgeS005G039082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 2 q11EdgeS005G039082P02LogP2 q11EdgeS005G039082P02LogP3 q11EdgeS005G039082P02LogP2_exact hBridge19
theorem q11EdgeS005G039082P02LogP4_exact : (q11EdgeS005G039082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P02LogP4 := by
  have hBridge1 : q11EdgeS005G039082P02LogP4 = N3.frac (2626074196876703570549335309049806330327969763527897080551156075318610440336466187890625) (1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161) := by simp only [q11EdgeS005G039082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P02LogP3 = N3.frac (366843006703321440107644286244614217921219053293172662240948140625) (1092818042289800336470636224147876019386855790068428454858426182043056721) := by simp only [q11EdgeS005G039082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge10 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge9.trans hBridge8
  have hInt11 : (1092818042289800336470636224147876019386855790068428454858426182043056721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (366843006703321440107644286244614217921219053293172662240948140625 : Int) * (7158577780932048999025 : Int) * (1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161 : Int) = (2626074196876703570549335309049806330327969763527897080551156075318610440336466187890625 : Int) * 1092818042289800336470636224147876019386855790068428454858426182043056721 * 1030028604568910962774641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P02LogP3 * (q11EdgeS005G039082P02LogY ^ 2)) = N3.frac (2626074196876703570549335309049806330327969763527897080551156075318610440336466187890625) (1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2626074196876703570549335309049806330327969763527897080551156075318610440336466187890625 : Int) * 1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161 = (2626074196876703570549335309049806330327969763527897080551156075318610440336466187890625 : Int) * 1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P02LogP3 * (q11EdgeS005G039082P02LogY ^ 2)) = q11EdgeS005G039082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 3 q11EdgeS005G039082P02LogP3 q11EdgeS005G039082P02LogP4 q11EdgeS005G039082P02LogP3_exact hBridge19
theorem q11EdgeS005G039082P02LogP5_exact : (q11EdgeS005G039082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P02LogP5 := by
  have hBridge1 : q11EdgeS005G039082P02LogP5 = N3.frac (18798956396840545406345446481405527953768105475754951169017018460678735933975900945224650989941714607431640625) (1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201) := by simp only [q11EdgeS005G039082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P02LogP4 = N3.frac (2626074196876703570549335309049806330327969763527897080551156075318610440336466187890625) (1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161) := by simp only [q11EdgeS005G039082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge10 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge9.trans hBridge8
  have hInt11 : (1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2626074196876703570549335309049806330327969763527897080551156075318610440336466187890625 : Int) * (7158577780932048999025 : Int) * (1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201 : Int) = (18798956396840545406345446481405527953768105475754951169017018460678735933975900945224650989941714607431640625 : Int) * 1125633843147492168590168370257714387290085897149742031048654772082937881956536124648691103412161 * 1030028604568910962774641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P02LogP4 * (q11EdgeS005G039082P02LogY ^ 2)) = N3.frac (18798956396840545406345446481405527953768105475754951169017018460678735933975900945224650989941714607431640625) (1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18798956396840545406345446481405527953768105475754951169017018460678735933975900945224650989941714607431640625 : Int) * 1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201 = (18798956396840545406345446481405527953768105475754951169017018460678735933975900945224650989941714607431640625 : Int) * 1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P02LogP4 * (q11EdgeS005G039082P02LogY ^ 2)) = q11EdgeS005G039082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 4 q11EdgeS005G039082P02LogP4 q11EdgeS005G039082P02LogP5 q11EdgeS005G039082P02LogP4_exact hBridge19
theorem q11EdgeS005G039082P02LogP6_exact : (q11EdgeS005G039082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P02LogP6 := by
  have hBridge1 : q11EdgeS005G039082P02LogP6 = N3.frac (134573791567133139041335435204488130855373957735846941349158276437734668424912993711330720649320948992791715890019193970644775390625) (1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841) := by simp only [q11EdgeS005G039082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P02LogP5 = N3.frac (18798956396840545406345446481405527953768105475754951169017018460678735933975900945224650989941714607431640625) (1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201) := by simp only [q11EdgeS005G039082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge10 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge9.trans hBridge8
  have hInt11 : (1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18798956396840545406345446481405527953768105475754951169017018460678735933975900945224650989941714607431640625 : Int) * (7158577780932048999025 : Int) * (1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841 : Int) = (134573791567133139041335435204488130855373957735846941349158276437734668424912993711330720649320948992791715890019193970644775390625 : Int) * 1159435056712751757950622777951224022805267616180485834696042757356224050635563608658695780353179699270284722047181809201 * 1030028604568910962774641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P02LogP5 * (q11EdgeS005G039082P02LogY ^ 2)) = N3.frac (134573791567133139041335435204488130855373957735846941349158276437734668424912993711330720649320948992791715890019193970644775390625) (1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (134573791567133139041335435204488130855373957735846941349158276437734668424912993711330720649320948992791715890019193970644775390625 : Int) * 1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841 = (134573791567133139041335435204488130855373957735846941349158276437734668424912993711330720649320948992791715890019193970644775390625 : Int) * 1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P02LogP5 * (q11EdgeS005G039082P02LogY ^ 2)) = q11EdgeS005G039082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02LogY ^ 2) 5 q11EdgeS005G039082P02LogP5 q11EdgeS005G039082P02LogP6 q11EdgeS005G039082P02LogP5_exact hBridge19
def q11EdgeS005G039082P02LogPositive : QI := ⟨((-14779273933 : Rat) / 17179869184), ((-472936765855 : Rat) / 549755813888)⟩
theorem q11EdgeS005G039082P02LogPositive_exact : logPos q11EdgeS005G039082P02LogArgument q11EdgeS005G039082P02LogK = q11EdgeS005G039082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082P02LogArgument q11EdgeS005G039082P02LogK q11EdgeS005G039082P02LogDown q11EdgeS005G039082P02LogUp q11EdgeS005G039082P02LogY q11EdgeS005G039082P02LogH0 q11EdgeS005G039082P02LogP6 q11EdgeS005G039082P02LogPositive
    q11EdgeS005G039082P02LogDown_exact q11EdgeS005G039082P02LogUp_exact q11EdgeS005G039082P02LogY_exact q11EdgeS005G039082P02LogH0_exact q11EdgeS005G039082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P02LogDown = N3.frac (465147434983) (549755813888) := by simp only [q11EdgeS005G039082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P02LogUp = N3.frac (930294869967) (1099511627776) := by simp only [q11EdgeS005G039082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P02LogY = N3.frac (-84608378905) (1014903248871) := by simp only [q11EdgeS005G039082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082P02LogH0 = N3.frac (29828062163877184233901790701575872792920337372345691395415323051117875230227897609869518106506742057633067700955714794484) (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159) := by simp only [q11EdgeS005G039082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082P02LogP6 = N3.frac (134573791567133139041335435204488130855373957735846941349158276437734668424912993711330720649320948992791715890019193970644775390625) (1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841) := by simp only [q11EdgeS005G039082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (465147434983 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1014903248871 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-84608378905 : Int) * 1 < (0 : Int) * 1014903248871 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G039082P02LogY) = N3.frac (84608378905) (1014903248871) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-84608378905) (1014903248871))
  have hInt18 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-84608378905 : Int) * (29828062163877184233901790701575872792920337372345691395415323051117875230227897609869518106506742057633067700955714794484 : Int) * (30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489 : Int) = (-2523703985563215007546454854236937225869484505879856326227497832551961871297636070477384055565080577949317939499978347956816475960020 : Int) * 1014903248871 * 29758833122293961787399317967414749918668535481965803090531764105476417299646132622239858362398278947937307865877666436159 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogH0) = N3.frac (-2523703985563215007546454854236937225869484505879856326227497832551961871297636070477384055565080577949317939499978347956816475960020) (30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2523703985563215007546454854236937225869484505879856326227497832551961871297636070477384055565080577949317939499978347956816475960020 : Int) * (30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489 : Int) = (-5047407971126430015092909708473874451738969011759712652454995665103923742595272140954768111130161155898635878999956695913632951920040 : Int) * 1 * 30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogH0)) = N3.frac (-5047407971126430015092909708473874451738969011759712652454995665103923742595272140954768111130161155898635878999956695913632951920040) (30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1212049497498397466016205020226765084507794175768670772648709365576753056079743464049269109042670195476954762723265244308596012940955705751817031887309341511 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (84608378905 : Int) * (134573791567133139041335435204488130855373957735846941349158276437734668424912993711330720649320948992791715890019193970644775390625 : Int) * (1212049497498397466016205020226765084507794175768670772648709365576753056079743464049269109042670195476954762723265244308596012940955705751817031887309341511 : Int) = (11386070347594494372591356958984407931986701571583993914754895355660588465949578113586151804464454483336299611767853271191004603408619384765625 : Int) * 1014903248871 * 1194251273554111836629547972953603947935345593767362502792321958993908579742814155515716685920470088041560111392082555721697825236792325223271841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) = N3.frac (11386070347594494372591356958984407931986701571583993914754895355660588465949578113586151804464454483336299611767853271191004603408619384765625) (1212049497498397466016205020226765084507794175768670772648709365576753056079743464049269109042670195476954762723265244308596012940955705751817031887309341511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1014903248871 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-84608378905 : Int) * (-84608378905 : Int) * (1030028604568910962774641 : Int) = (7158577780932048999025 : Int) * 1014903248871 * 1014903248871 := by decide +kernel
  have hBridge37 : (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) = N3.frac (7158577780932048999025) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G039082P02LogY ^ 2) = (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogY) := pow_two q11EdgeS005G039082P02LogY
  have hBridge39 : (q11EdgeS005G039082P02LogY ^ 2) = N3.frac (7158577780932048999025) (1030028604568910962774641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1030028604568910962774641 - (7158577780932048999025 : Int) * 1) * (1030028604568910962774641 : Int) = (1022870026787978913775616 : Int) * 1 * 1030028604568910962774641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2)) = N3.frac (1022870026787978913775616) (1030028604568910962774641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1212049497498397466016205020226765084507794175768670772648709365576753056079743464049269109042670195476954762723265244308596012940955705751817031887309341511 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1030028604568910962774641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1203625895897728127798411948374821007245863317427914337151535980718629368852950456937295402914909884671547438147679200790089239912709768248717123150975860736 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1022870026787978913775616 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (11386070347594494372591356958984407931986701571583993914754895355660588465949578113586151804464454483336299611767853271191004603408619384765625 : Int) * 1030028604568910962774641 * (1203625895897728127798411948374821007245863317427914337151535980718629368852950456937295402914909884671547438147679200790089239912709768248717123150975860736 : Int) = (11386070347594494372591356958984407931986701571583993914754895355660588465949578113586151804464454483336299611767853271191004603408619384765625 : Int) * 1212049497498397466016205020226765084507794175768670772648709365576753056079743464049269109042670195476954762723265244308596012940955705751817031887309341511 * (1022870026787978913775616 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) / ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2))) = N3.frac (11386070347594494372591356958984407931986701571583993914754895355660588465949578113586151804464454483336299611767853271191004603408619384765625) (1203625895897728127798411948374821007245863317427914337151535980718629368852950456937295402914909884671547438147679200790089239912709768248717123150975860736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1203625895897728127798411948374821007245863317427914337151535980718629368852950456937295402914909884671547438147679200790089239912709768248717123150975860736 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (11386070347594494372591356958984407931986701571583993914754895355660588465949578113586151804464454483336299611767853271191004603408619384765625 : Int) * (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 : Int) = (11386070347594494372591356958984407931986701571583993914754895355660588465949578113586151804464454483336299611767853271191004603408619384765625 : Int) * 1 * 1203625895897728127798411948374821007245863317427914337151535980718629368852950456937295402914909884671547438147679200790089239912709768248717123150975860736 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) / ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2)))) = N3.frac (11386070347594494372591356958984407931986701571583993914754895355660588465949578113586151804464454483336299611767853271191004603408619384765625) (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G039082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G039082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G039082P02LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G039082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((930294869967 : Int) * 549755813888 - (465147434983 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G039082P02LogUp - q11EdgeS005G039082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (930294869966 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (465147434983 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (930294869966 : Int) = (1 : Int) * 1099511627776 * (465147434983 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P02LogUp - q11EdgeS005G039082P02LogDown) / q11EdgeS005G039082P02LogDown) = N3.frac (1) (930294869966) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-5047407971126430015092909708473874451738969011759712652454995665103923742595272140954768111130161155898635878999956695913632951920040 : Int) * 601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 - (11386070347594494372591356958984407931986701571583993914754895355660588465949578113586151804464454483336299611767853271191004603408619384765625 : Int) * 30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489) * (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 : Int) = (-100574850518893524433253861423963619463082381435839804005914022212621118380003954798969298553980619648669569922133601353352941908552382810714890134052306105 : Int) * 30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489 * 601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) / ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2))))) = N3.frac (-100574850518893524433253861423963619463082381435839804005914022212621118380003954798969298553980619648669569922133601353352941908552382810714890134052306105) (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G039082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (286966775869781524610140788167672397433725194317797264373668666057259885991323103174518442848899336974989757096214103887102422693421785413913040912384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-100574850518893524433253861423963619463082381435839804005914022212621118380003954798969298553980619648669569922133601353352941908552382810714890134052306105 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368) * (286966775869781524610140788167672397433725194317797264373668666057259885991323103174518442848899336974989757096214103887102422693421785413913040912384000000000000000000000 : Int) = (-246868037516650091113716937719717890898027868069394740907596084488775669270292128906956610159247676091386238892209956606263508624065508163508486578649336297883776175610637 : Int) * 601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) / ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2))))) + ((q11EdgeS005G039082P02LogK : Rat) * L2.hi)) = N3.frac (-246868037516650091113716937719717890898027868069394740907596084488775669270292128906956610159247676091386238892209956606263508624065508163508486578649336297883776175610637) (286966775869781524610140788167672397433725194317797264373668666057259885991323103174518442848899336974989757096214103887102422693421785413913040912384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-5047407971126430015092909708473874451738969011759712652454995665103923742595272140954768111130161155898635878999956695913632951920040 : Int) * 601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 + (11386070347594494372591356958984407931986701571583993914754895355660588465949578113586151804464454483336299611767853271191004603408619384765625 : Int) * 30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489) * (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 : Int) = (-100574850518870752292558672435218436749164412619975830602770854224791608589292633622037399397753447345060641013166928754129406202010000801508072895282774855 : Int) * 30202336418426066678337493994938793805182679675210633386301339929670997040684208716941770801028891007520497617108587187897801210326489 * 601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) / ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2))))) = N3.frac (-100574850518870752292558672435218436749164412619975830602770854224791608589292633622037399397753447345060641013166928754129406202010000801508072895282774855) (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (930294869966 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (85973278278409151985600853455344357660418808387708166939395427194187812060925032638378243065350706047967674153405657199292088565193554874908365939355418624 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-100574850518870752292558672435218436749164412619975830602770854224791608589292633622037399397753447345060641013166928754129406202010000801508072895282774855 : Int) * 930294869966 + (1 : Int) * 601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368) * (85973278278409151985600853455344357660418808387708166939395427194187812060925032638378243065350706047967674153405657199292088565193554874908365939355418624 : Int) = (-14367835788317692386660342786441016090085079970899442127423482603976993739232558615811447854902227612813726499003579012205854155336735374863962155186590401 : Int) * 601812947948864063899205974187410503622931658713957168575767990359314684426475228468647701457454942335773719073839600395044619956354884124358561575487930368 * 930294869966 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) / ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2))))) + ((q11EdgeS005G039082P02LogUp - q11EdgeS005G039082P02LogDown) / q11EdgeS005G039082P02LogDown)) = N3.frac (-14367835788317692386660342786441016090085079970899442127423482603976993739232558615811447854902227612813726499003579012205854155336735374863962155186590401) (85973278278409151985600853455344357660418808387708166939395427194187812060925032638378243065350706047967674153405657199292088565193554874908365939355418624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G039082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (85973278278409151985600853455344357660418808387708166939395427194187812060925032638378243065350706047967674153405657199292088565193554874908365939355418624 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (40995253695683074944305826881096056776246456331113894910524095151037126570189014739216920406985619567855679585173443412443203241917397916273291558912000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-14367835788317692386660342786441016090085079970899442127423482603976993739232558615811447854902227612813726499003579012205854155336735374863962155186590401 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 85973278278409151985600853455344357660418808387708166939395427194187812060925032638378243065350706047967674153405657199292088565193554874908365939355418624) * (40995253695683074944305826881096056776246456331113894910524095151037126570189014739216920406985619567855679585173443412443203241917397916273291558912000000000000000000000 : Int) = (-35266862502332966269907299348691970514310762675403608599136513855410218442343294023979281742545201493873643979665885087864126007741325500287733757678787008943230657077429 : Int) * 85973278278409151985600853455344357660418808387708166939395427194187812060925032638378243065350706047967674153405657199292088565193554874908365939355418624 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) / ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2))))) + ((q11EdgeS005G039082P02LogUp - q11EdgeS005G039082P02LogDown) / q11EdgeS005G039082P02LogDown)) + ((q11EdgeS005G039082P02LogK : Rat) * L2.lo)) = N3.frac (-35266862502332966269907299348691970514310762675403608599136513855410218442343294023979281742545201493873643979665885087864126007741325500287733757678787008943230657077429) (40995253695683074944305826881096056776246456331113894910524095151037126570189014739216920406985619567855679585173443412443203241917397916273291558912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (286966775869781524610140788167672397433725194317797264373668666057259885991323103174518442848899336974989757096214103887102422693421785413913040912384000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-945873531712 : Int) * 286966775869781524610140788167672397433725194317797264373668666057259885991323103174518442848899336974989757096214103887102422693421785413913040912384000000000000000000000 ≤ (-246868037516650091113716937719717890898027868069394740907596084488775669270292128906956610159247676091386238892209956606263508624065508163508486578649336297883776175610637 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-246868037516650091113716937719717890898027868069394740907596084488775669270292128906956610159247676091386238892209956606263508624065508163508486578649336297883776175610637 : Int) * 1099511627776 < ((-945873531712 : Int)+1) * 286966775869781524610140788167672397433725194317797264373668666057259885991323103174518442848899336974989757096214103887102422693421785413913040912384000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) / ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2))))) + ((q11EdgeS005G039082P02LogK : Rat) * L2.hi))) = N3.frac (-945873531712) 1099511627776 := root129_rdn_cert (-945873531712 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (40995253695683074944305826881096056776246456331113894910524095151037126570189014739216920406985619567855679585173443412443203241917397916273291558912000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-945873531710 : Int)-1) * 40995253695683074944305826881096056776246456331113894910524095151037126570189014739216920406985619567855679585173443412443203241917397916273291558912000000000000000000000 < (-35266862502332966269907299348691970514310762675403608599136513855410218442343294023979281742545201493873643979665885087864126007741325500287733757678787008943230657077429 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-35266862502332966269907299348691970514310762675403608599136513855410218442343294023979281742545201493873643979665885087864126007741325500287733757678787008943230657077429 : Int) * 1099511627776 ≤ (-945873531710 : Int) * 40995253695683074944305826881096056776246456331113894910524095151037126570189014739216920406985619567855679585173443412443203241917397916273291558912000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) / ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2))))) + ((q11EdgeS005G039082P02LogUp - q11EdgeS005G039082P02LogDown) / q11EdgeS005G039082P02LogDown)) + ((q11EdgeS005G039082P02LogK : Rat) * L2.lo))) = N3.frac (-945873531710) 1099511627776 := root129_rup_cert (-945873531710 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G039082P02LogPositive.lo = N3.frac (-14779273933) (17179869184) := by simp only [q11EdgeS005G039082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G039082P02LogPositive.hi = N3.frac (-472936765855) (549755813888) := by simp only [q11EdgeS005G039082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-945873531712 : Int) * 17179869184 = (-14779273933 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) / ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2))))) + ((q11EdgeS005G039082P02LogK : Rat) * L2.hi))) = q11EdgeS005G039082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-945873531710 : Int) * 549755813888 = (-472936765855 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G039082P02LogY * q11EdgeS005G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P02LogY) * q11EdgeS005G039082P02LogP6) / ((1 : Rat) - (q11EdgeS005G039082P02LogY ^ 2))))) + ((q11EdgeS005G039082P02LogUp - q11EdgeS005G039082P02LogDown) / q11EdgeS005G039082P02LogDown)) + ((q11EdgeS005G039082P02LogK : Rat) * L2.lo))) = q11EdgeS005G039082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G039082P02LogValue : QI := ⟨((-14779273933 : Rat) / 17179869184), ((-472936765855 : Rat) / 549755813888)⟩
theorem q11EdgeS005G039082P02LogValue_exact : logI q11EdgeS005G039082P02LogArgument = q11EdgeS005G039082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082P02LogArgument q11EdgeS005G039082P02LogK q11EdgeS005G039082P02LogPositive q11EdgeS005G039082P02LogValue q11EdgeS005G039082P02LogK_exact q11EdgeS005G039082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P02LogArgument = N3.frac (466374488656919645794731848269003515266899935085801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (466374488656919645794731848269003515266899935085801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P02LogPositive.lo = N3.frac (-14779273933) (17179869184) := by simp only [q11EdgeS005G039082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082P02LogPositive.hi = N3.frac (-472936765855) (549755813888) := by simp only [q11EdgeS005G039082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082P02LogValue.lo = N3.frac (-14779273933) (17179869184) := by simp only [q11EdgeS005G039082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082P02LogValue.hi = N3.frac (-472936765855) (549755813888) := by simp only [q11EdgeS005G039082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-14779273933 : Int) * 17179869184 = (-14779273933 : Int) * 17179869184 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P02LogPositive.lo = q11EdgeS005G039082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-472936765855 : Int) * 549755813888 = (-472936765855 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082P02LogPositive.hi = q11EdgeS005G039082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082P02AtanMagnitude : Rat := ((21575542430987531220662099 : Rat) / 932983100370150000000000)
def q11EdgeS005G039082P02AtanReduced : Rat := ((932983100370150000000000 : Rat) / 21575542430987531220662099)
def q11EdgeS005G039082P02AtanRatio : Rat := ((932983100370150000000000 : Rat) / 21575542430987531220662099)
def q11EdgeS005G039082P02AtanDown : Rat := ((47545769505 : Rat) / 1099511627776)
def q11EdgeS005G039082P02AtanUp : Rat := ((23772884753 : Rat) / 549755813888)
def q11EdgeS005G039082P02AtanIndex : Nat := 0
theorem q11EdgeS005G039082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082P02AtanArgument = q11EdgeS005G039082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082P02AtanArgument = N3.frac (-21575542430987531220662099) (932983100370150000000000) := by simp only [q11EdgeS005G039082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-21575542430987531220662099 : Int) * 1 < (0 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G039082P02AtanArgument) = N3.frac (21575542430987531220662099) (932983100370150000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-21575542430987531220662099) (932983100370150000000000))
  have hBridge8 : q11EdgeS005G039082P02AtanMagnitude = N3.frac (21575542430987531220662099) (932983100370150000000000) := by simp only [q11EdgeS005G039082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21575542430987531220662099 : Int) * 932983100370150000000000 = (21575542430987531220662099 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G039082P02AtanArgument) = q11EdgeS005G039082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G039082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082P02AtanMagnitude = q11EdgeS005G039082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G039082P02AtanMagnitude = N3.frac (21575542430987531220662099) (932983100370150000000000) := by simp only [q11EdgeS005G039082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 932983100370150000000000 < (21575542430987531220662099 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (21575542430987531220662099 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21575542430987531220662099 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 932983100370150000000000 * (21575542430987531220662099 : Int) = (932983100370150000000000 : Int) * 1 * (21575542430987531220662099 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082P02AtanMagnitude) = N3.frac (932983100370150000000000) (21575542430987531220662099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082P02AtanReduced = N3.frac (932983100370150000000000) (21575542430987531220662099) := by simp only [q11EdgeS005G039082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (21575542430987531220662099 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (21575542430987531220662099 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (932983100370150000000000 : Int) * 21575542430987531220662099 = (932983100370150000000000 : Int) * 21575542430987531220662099 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082P02AtanMagnitude) = q11EdgeS005G039082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082P02AtanIndex_exact : atIdx q11EdgeS005G039082P02AtanReduced = q11EdgeS005G039082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G039082P02AtanReduced = N3.frac (932983100370150000000000) (21575542430987531220662099) := by simp only [q11EdgeS005G039082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (21575542430987531220662099 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (932983100370150000000000 : Int) * 8 < (1 : Int) * 21575542430987531220662099 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082P02AtanIndex]
theorem q11EdgeS005G039082P02AtanRatio_exact : (q11EdgeS005G039082P02AtanReduced - (q11EdgeS005G039082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082P02AtanReduced * ((q11EdgeS005G039082P02AtanIndex : Rat) / 4)) = q11EdgeS005G039082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G039082P02AtanReduced = N3.frac (932983100370150000000000) (21575542430987531220662099) := by simp only [q11EdgeS005G039082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (21575542430987531220662099 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21575542430987531220662099 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((932983100370150000000000 : Int) * 1 - (0 : Int) * 21575542430987531220662099) * (21575542430987531220662099 : Int) = (932983100370150000000000 : Int) * 21575542430987531220662099 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P02AtanReduced - ((q11EdgeS005G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (932983100370150000000000) (21575542430987531220662099) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (21575542430987531220662099 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (932983100370150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 21575542430987531220662099 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P02AtanReduced * ((q11EdgeS005G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082P02AtanReduced * ((q11EdgeS005G039082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (21575542430987531220662099 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21575542430987531220662099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (932983100370150000000000 : Int) * 1 * (21575542430987531220662099 : Int) = (932983100370150000000000 : Int) * 21575542430987531220662099 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082P02AtanReduced - ((q11EdgeS005G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P02AtanReduced * ((q11EdgeS005G039082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (932983100370150000000000) (21575542430987531220662099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082P02AtanRatio = N3.frac (932983100370150000000000) (21575542430987531220662099) := by simp only [q11EdgeS005G039082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (21575542430987531220662099 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (21575542430987531220662099 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (932983100370150000000000 : Int) * 21575542430987531220662099 = (932983100370150000000000 : Int) * 21575542430987531220662099 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082P02AtanReduced - ((q11EdgeS005G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P02AtanReduced * ((q11EdgeS005G039082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082P02AtanDown_exact : rdn q11EdgeS005G039082P02AtanRatio = q11EdgeS005G039082P02AtanDown := by
  have hBridge1 : q11EdgeS005G039082P02AtanRatio = N3.frac (932983100370150000000000) (21575542430987531220662099) := by simp only [q11EdgeS005G039082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (21575542430987531220662099 : Nat) := by decide +kernel
  have hInt3 : (47545769505 : Int) * 21575542430987531220662099 ≤ (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 < ((47545769505 : Int)+1) * 21575542430987531220662099 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082P02AtanRatio) = N3.frac (47545769505) 1099511627776 := root129_rdn_cert (47545769505 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (47545769505 : Int) * 1099511627776 = (47545769505 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082P02AtanRatio) = q11EdgeS005G039082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082P02AtanUp_exact : rup q11EdgeS005G039082P02AtanRatio = q11EdgeS005G039082P02AtanUp := by
  have hBridge1 : q11EdgeS005G039082P02AtanRatio = N3.frac (932983100370150000000000) (21575542430987531220662099) := by simp only [q11EdgeS005G039082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (21575542430987531220662099 : Nat) := by decide +kernel
  have hInt3 : ((47545769506 : Int)-1) * 21575542430987531220662099 < (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 ≤ (47545769506 : Int) * 21575542430987531220662099 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082P02AtanRatio) = N3.frac (47545769506) 1099511627776 := root129_rup_cert (47545769506 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P02AtanUp = N3.frac (23772884753) (549755813888) := by simp only [q11EdgeS005G039082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (47545769506 : Int) * 549755813888 = (23772884753 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082P02AtanRatio) = q11EdgeS005G039082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082P02AtanH0 : Rat := ((198709445082983387666491159200206074537134296476503048355808375142643632166096117588471869172418807516531815744173929649977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G039082P02AtanH1 : Rat := ((164286718847251757800492827153192073325715951698365084351430603529160933947319827077867636005074197 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G039082P02AtanH2 : Rat := ((135865774965294622260507088280492772096045869259522521972514602422301758877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G039082P02AtanH3 : Rat := ((16053172322619715957393547404193721708176743723911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G039082P02AtanH4 : Rat := ((13277838613980517630262711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G039082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P02AtanP1 : Rat := ((2260600197822587945025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G039082P02AtanP2 : Rat := ((5110313254395523750823331267150452422250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G039082P02AtanP3 : Rat := ((11552375153821914185396635505464916593249010003891300204271890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G039082P02AtanP4 : Rat := ((26115301558050569048364965411368500292276618782525370935579788076944830360590312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G039082P02AtanP5 : Rat := ((59036255868325655569040941675364224534257900426710689417642605493784174202421086943453729679745986337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G039082P02AtanP6 : Rat := ((133457371694641895436224197854417211251724381081466462584907705883101431310494126289361809462960985498828957705130299511962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G039082P02AtanH6_exact : hsum (-q11EdgeS005G039082P02AtanDown ^ 2) 6 0 = q11EdgeS005G039082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge8 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (-2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082P02AtanH5_exact : hsum (-q11EdgeS005G039082P02AtanDown ^ 2) 5 1 = q11EdgeS005G039082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge8 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (-2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2260600197822587945025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH6)) = q11EdgeS005G039082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P02AtanDown ^ 2) 5 0 q11EdgeS005G039082P02AtanH6 q11EdgeS005G039082P02AtanH5 q11EdgeS005G039082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c8be90a3577112e9 : q11EdgeS005G039082P02AtanH4 = N3.frac (13277838613980517630262711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanH4_exact : hsum (-q11EdgeS005G039082P02AtanDown ^ 2) 4 2 = q11EdgeS005G039082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge8 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (-2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P02AtanH4 = N3.frac (13277838613980517630262711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c8be90a3577112e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2260600197822587945025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2260600197822587945025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH5) = N3.frac (-2260600197822587945025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2260600197822587945025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13277838613980517630262711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH5)) = N3.frac (13277838613980517630262711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13277838613980517630262711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13277838613980517630262711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH5)) = q11EdgeS005G039082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P02AtanDown ^ 2) 4 1 q11EdgeS005G039082P02AtanH5 q11EdgeS005G039082P02AtanH4 q11EdgeS005G039082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d4832a7a35cd09c8 : q11EdgeS005G039082P02AtanH3 = N3.frac (16053172322619715957393547404193721708176743723911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanH3_exact : hsum (-q11EdgeS005G039082P02AtanDown ^ 2) 3 3 = q11EdgeS005G039082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge8 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (-2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P02AtanH3 = N3.frac (16053172322619715957393547404193721708176743723911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4832a7a35cd09c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P02AtanH4 = N3.frac (13277838613980517630262711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c8be90a3577112e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2260600197822587945025 : Int) * (13277838613980517630262711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3335098288602306120997965097913072576930606975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH4) = N3.frac (-3335098288602306120997965097913072576930606975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3335098288602306120997965097913072576930606975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16053172322619715957393547404193721708176743723911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH4)) = N3.frac (16053172322619715957393547404193721708176743723911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16053172322619715957393547404193721708176743723911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16053172322619715957393547404193721708176743723911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH4)) = q11EdgeS005G039082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P02AtanDown ^ 2) 3 2 q11EdgeS005G039082P02AtanH4 q11EdgeS005G039082P02AtanH3 q11EdgeS005G039082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b875ae79e766e656 : q11EdgeS005G039082P02AtanH2 = N3.frac (135865774965294622260507088280492772096045869259522521972514602422301758877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanH2_exact : hsum (-q11EdgeS005G039082P02AtanDown ^ 2) 2 4 = q11EdgeS005G039082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge8 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (-2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P02AtanH2 = N3.frac (135865774965294622260507088280492772096045869259522521972514602422301758877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b875ae79e766e656
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P02AtanH3 = N3.frac (16053172322619715957393547404193721708176743723911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4832a7a35cd09c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2260600197822587945025 : Int) * (16053172322619715957393547404193721708176743723911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-36289804528194223481363855342390724534078159980027560569815015445992775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH3) = N3.frac (-36289804528194223481363855342390724534078159980027560569815015445992775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-36289804528194223481363855342390724534078159980027560569815015445992775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135865774965294622260507088280492772096045869259522521972514602422301758877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH3)) = N3.frac (135865774965294622260507088280492772096045869259522521972514602422301758877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135865774965294622260507088280492772096045869259522521972514602422301758877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135865774965294622260507088280492772096045869259522521972514602422301758877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH3)) = q11EdgeS005G039082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P02AtanDown ^ 2) 2 3 q11EdgeS005G039082P02AtanH3 q11EdgeS005G039082P02AtanH2 q11EdgeS005G039082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_68f9f0fc3d7e936c : q11EdgeS005G039082P02AtanH1 = N3.frac (164286718847251757800492827153192073325715951698365084351430603529160933947319827077867636005074197) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanH1_exact : hsum (-q11EdgeS005G039082P02AtanDown ^ 2) 1 5 = q11EdgeS005G039082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge8 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (-2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P02AtanH1 = N3.frac (164286718847251757800492827153192073325715951698365084351430603529160933947319827077867636005074197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68f9f0fc3d7e936c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P02AtanH2 = N3.frac (135865774965294622260507088280492772096045869259522521972514602422301758877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b875ae79e766e656
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2260600197822587945025 : Int) * (135865774965294622260507088280492772096045869259522521972514602422301758877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-61427639552772847974614740621146499564098841032392978163866757716661645929831757966814896347385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH2) = N3.frac (-61427639552772847974614740621146499564098841032392978163866757716661645929831757966814896347385) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-61427639552772847974614740621146499564098841032392978163866757716661645929831757966814896347385 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164286718847251757800492827153192073325715951698365084351430603529160933947319827077867636005074197 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH2)) = N3.frac (164286718847251757800492827153192073325715951698365084351430603529160933947319827077867636005074197) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164286718847251757800492827153192073325715951698365084351430603529160933947319827077867636005074197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164286718847251757800492827153192073325715951698365084351430603529160933947319827077867636005074197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH2)) = q11EdgeS005G039082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P02AtanDown ^ 2) 1 4 q11EdgeS005G039082P02AtanH2 q11EdgeS005G039082P02AtanH1 q11EdgeS005G039082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_35004d471f086cc7 : q11EdgeS005G039082P02AtanH0 = N3.frac (198709445082983387666491159200206074537134296476503048355808375142643632166096117588471869172418807516531815744173929649977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanH0_exact : hsum (-q11EdgeS005G039082P02AtanDown ^ 2) 0 6 = q11EdgeS005G039082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge8 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (-2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P02AtanH0 = N3.frac (198709445082983387666491159200206074537134296476503048355808375142643632166096117588471869172418807516531815744173929649977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35004d471f086cc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P02AtanH1 = N3.frac (164286718847251757800492827153192073325715951698365084351430603529160933947319827077867636005074197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68f9f0fc3d7e936c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2260600197822587945025 : Int) * (164286718847251757800492827153192073325715951698365084351430603529160933947319827077867636005074197 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-123795529708573737014617044025839786253049571347162132152395310986234729200654398010823030151805504032728497727627339975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH1) = N3.frac (-123795529708573737014617044025839786253049571347162132152395310986234729200654398010823030151805504032728497727627339975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-123795529708573737014617044025839786253049571347162132152395310986234729200654398010823030151805504032728497727627339975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198709445082983387666491159200206074537134296476503048355808375142643632166096117588471869172418807516531815744173929649977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH1)) = N3.frac (198709445082983387666491159200206074537134296476503048355808375142643632166096117588471869172418807516531815744173929649977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198709445082983387666491159200206074537134296476503048355808375142643632166096117588471869172418807516531815744173929649977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198709445082983387666491159200206074537134296476503048355808375142643632166096117588471869172418807516531815744173929649977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P02AtanDown ^ 2)) * q11EdgeS005G039082P02AtanH1)) = q11EdgeS005G039082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P02AtanDown ^ 2) 0 5 q11EdgeS005G039082P02AtanH1 q11EdgeS005G039082P02AtanH0 q11EdgeS005G039082P02AtanH1_exact hBridge33
theorem q11EdgeS005G039082P02AtanP0_exact : (q11EdgeS005G039082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G039082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9da6fbdb98cd2c8f : q11EdgeS005G039082P02AtanP1 = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanP1_exact : (q11EdgeS005G039082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G039082P02AtanP1 = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9da6fbdb98cd2c8f
  have hBridge2 : q11EdgeS005G039082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge10 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2260600197822587945025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P02AtanP0 * (q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2260600197822587945025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2260600197822587945025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P02AtanP0 * (q11EdgeS005G039082P02AtanDown ^ 2)) = q11EdgeS005G039082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02AtanDown ^ 2) 0 q11EdgeS005G039082P02AtanP0 q11EdgeS005G039082P02AtanP1 q11EdgeS005G039082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d7b0467f16e577e8 : q11EdgeS005G039082P02AtanP2 = N3.frac (5110313254395523750823331267150452422250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanP2_exact : (q11EdgeS005G039082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G039082P02AtanP2 = N3.frac (5110313254395523750823331267150452422250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d7b0467f16e577e8
  have hBridge2 : q11EdgeS005G039082P02AtanP1 = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9da6fbdb98cd2c8f
  have hBridge3 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge10 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2260600197822587945025 : Int) * (2260600197822587945025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5110313254395523750823331267150452422250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P02AtanP1 * (q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (5110313254395523750823331267150452422250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5110313254395523750823331267150452422250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5110313254395523750823331267150452422250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P02AtanP1 * (q11EdgeS005G039082P02AtanDown ^ 2)) = q11EdgeS005G039082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02AtanDown ^ 2) 1 q11EdgeS005G039082P02AtanP1 q11EdgeS005G039082P02AtanP2 q11EdgeS005G039082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_319239ed02cb0fb7 : q11EdgeS005G039082P02AtanP3 = N3.frac (11552375153821914185396635505464916593249010003891300204271890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanP3_exact : (q11EdgeS005G039082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G039082P02AtanP3 = N3.frac (11552375153821914185396635505464916593249010003891300204271890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_319239ed02cb0fb7
  have hBridge2 : q11EdgeS005G039082P02AtanP2 = N3.frac (5110313254395523750823331267150452422250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d7b0467f16e577e8
  have hBridge3 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge10 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5110313254395523750823331267150452422250625 : Int) * (2260600197822587945025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11552375153821914185396635505464916593249010003891300204271890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P02AtanP2 * (q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (11552375153821914185396635505464916593249010003891300204271890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11552375153821914185396635505464916593249010003891300204271890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11552375153821914185396635505464916593249010003891300204271890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P02AtanP2 * (q11EdgeS005G039082P02AtanDown ^ 2)) = q11EdgeS005G039082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02AtanDown ^ 2) 2 q11EdgeS005G039082P02AtanP2 q11EdgeS005G039082P02AtanP3 q11EdgeS005G039082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_901cc774816c00fc : q11EdgeS005G039082P02AtanP4 = N3.frac (26115301558050569048364965411368500292276618782525370935579788076944830360590312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanP4_exact : (q11EdgeS005G039082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G039082P02AtanP4 = N3.frac (26115301558050569048364965411368500292276618782525370935579788076944830360590312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_901cc774816c00fc
  have hBridge2 : q11EdgeS005G039082P02AtanP3 = N3.frac (11552375153821914185396635505464916593249010003891300204271890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_319239ed02cb0fb7
  have hBridge3 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge10 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11552375153821914185396635505464916593249010003891300204271890625 : Int) * (2260600197822587945025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (26115301558050569048364965411368500292276618782525370935579788076944830360590312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P02AtanP3 * (q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (26115301558050569048364965411368500292276618782525370935579788076944830360590312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26115301558050569048364965411368500292276618782525370935579788076944830360590312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (26115301558050569048364965411368500292276618782525370935579788076944830360590312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P02AtanP3 * (q11EdgeS005G039082P02AtanDown ^ 2)) = q11EdgeS005G039082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02AtanDown ^ 2) 3 q11EdgeS005G039082P02AtanP3 q11EdgeS005G039082P02AtanP4 q11EdgeS005G039082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_164889c031add1fb : q11EdgeS005G039082P02AtanP5 = N3.frac (59036255868325655569040941675364224534257900426710689417642605493784174202421086943453729679745986337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanP5_exact : (q11EdgeS005G039082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G039082P02AtanP5 = N3.frac (59036255868325655569040941675364224534257900426710689417642605493784174202421086943453729679745986337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_164889c031add1fb
  have hBridge2 : q11EdgeS005G039082P02AtanP4 = N3.frac (26115301558050569048364965411368500292276618782525370935579788076944830360590312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_901cc774816c00fc
  have hBridge3 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge10 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26115301558050569048364965411368500292276618782525370935579788076944830360590312890625 : Int) * (2260600197822587945025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (59036255868325655569040941675364224534257900426710689417642605493784174202421086943453729679745986337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P02AtanP4 * (q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (59036255868325655569040941675364224534257900426710689417642605493784174202421086943453729679745986337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59036255868325655569040941675364224534257900426710689417642605493784174202421086943453729679745986337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (59036255868325655569040941675364224534257900426710689417642605493784174202421086943453729679745986337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P02AtanP4 * (q11EdgeS005G039082P02AtanDown ^ 2)) = q11EdgeS005G039082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02AtanDown ^ 2) 4 q11EdgeS005G039082P02AtanP4 q11EdgeS005G039082P02AtanP5 q11EdgeS005G039082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c5f70a924b685b4d : q11EdgeS005G039082P02AtanP6 = N3.frac (133457371694641895436224197854417211251724381081466462584907705883101431310494126289361809462960985498828957705130299511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanP6_exact : (q11EdgeS005G039082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G039082P02AtanP6 = N3.frac (133457371694641895436224197854417211251724381081466462584907705883101431310494126289361809462960985498828957705130299511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c5f70a924b685b4d
  have hBridge2 : q11EdgeS005G039082P02AtanP5 = N3.frac (59036255868325655569040941675364224534257900426710689417642605493784174202421086943453729679745986337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_164889c031add1fb
  have hBridge3 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47545769505 : Int) * (47545769505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2260600197822587945025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P02AtanDown ^ 2) = (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanDown) := pow_two q11EdgeS005G039082P02AtanDown
  have hBridge10 : (q11EdgeS005G039082P02AtanDown ^ 2) = N3.frac (2260600197822587945025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59036255868325655569040941675364224534257900426710689417642605493784174202421086943453729679745986337890625 : Int) * (2260600197822587945025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (133457371694641895436224197854417211251724381081466462584907705883101431310494126289361809462960985498828957705130299511962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P02AtanP5 * (q11EdgeS005G039082P02AtanDown ^ 2)) = N3.frac (133457371694641895436224197854417211251724381081466462584907705883101431310494126289361809462960985498828957705130299511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133457371694641895436224197854417211251724381081466462584907705883101431310494126289361809462960985498828957705130299511962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (133457371694641895436224197854417211251724381081466462584907705883101431310494126289361809462960985498828957705130299511962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P02AtanP5 * (q11EdgeS005G039082P02AtanDown ^ 2)) = q11EdgeS005G039082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P02AtanDown ^ 2) 5 q11EdgeS005G039082P02AtanP5 q11EdgeS005G039082P02AtanP6 q11EdgeS005G039082P02AtanP5_exact hBridge19
def q11EdgeS005G039082P02AtanSeries : QI := ⟨((11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135 : Rat) / (77 * 2 ^ 520)), ((11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS005G039082P02AtanShifted : QI := ⟨((11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135 : Rat) / (77 * 2 ^ 520)), ((11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS005G039082P02AtanPositive : QI := ⟨((38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071 : Rat) / (7343292236328125 * 2 ^ 520)), ((38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS005G039082P02AtanValue : QI := ⟨((-839796329569 : Rat) / 549755813888), ((-26243635299 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_f9529713c73853a9 : q11EdgeS005G039082P02AtanSeries.lo = N3.frac (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dea945b1c94ba723 : q11EdgeS005G039082P02AtanSeries.hi = N3.frac (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanSeries_exact : atser q11EdgeS005G039082P02AtanRatio = q11EdgeS005G039082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082P02AtanRatio q11EdgeS005G039082P02AtanDown q11EdgeS005G039082P02AtanUp q11EdgeS005G039082P02AtanH0 q11EdgeS005G039082P02AtanP6 q11EdgeS005G039082P02AtanSeries
    q11EdgeS005G039082P02AtanDown_exact q11EdgeS005G039082P02AtanUp_exact q11EdgeS005G039082P02AtanH0_exact q11EdgeS005G039082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P02AtanDown = N3.frac (47545769505) (1099511627776) := by simp only [q11EdgeS005G039082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P02AtanUp = N3.frac (23772884753) (549755813888) := by simp only [q11EdgeS005G039082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P02AtanH0 = N3.frac (198709445082983387666491159200206074537134296476503048355808375142643632166096117588471869172418807516531815744173929649977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35004d471f086cc7
  have hBridge7 : q11EdgeS005G039082P02AtanP6 = N3.frac (133457371694641895436224197854417211251724381081466462584907705883101431310494126289361809462960985498828957705130299511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c5f70a924b685b4d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47545769505 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (47545769505 : Int) * (198709445082983387666491159200206074537134296476503048355808375142643632166096117588471869172418807516531815744173929649977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (9447793474381983747735048467453258168443436823502147585555134232480705631325209882536859936848339725507983188371623705767891770551385 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanH0) = N3.frac (9447793474381983747735048467453258168443436823502147585555134232480705631325209882536859936848339725507983188371623705767891770551385) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47545769505 : Int) * (133457371694641895436224197854417211251724381081466462584907705883101431310494126289361809462960985498828957705130299511962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6345333433336554803927027138689636272279379956688187057449728275616273127624343816210357526275670851334969070467518976587401587769775390625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanP6) = N3.frac (6345333433336554803927027138689636272279379956688187057449728275616273127624343816210357526275670851334969070467518976587401587769775390625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6345333433336554803927027138689636272279379956688187057449728275616273127624343816210357526275670851334969070467518976587401587769775390625 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (488102571795119600302079010668433559406106150514475927496132944278174855971103370477719809713513142410382236189809152045184737520751953125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanP6) / (13 : Rat)) = N3.frac (488102571795119600302079010668433559406106150514475927496132944278174855971103370477719809713513142410382236189809152045184737520751953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : ((9447793474381983747735048467453258168443436823502147585555134232480705631325209882536859936848339725507983188371623705767891770551385 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (488102571795119600302079010668433559406106150514475927496132944278174855971103370477719809713513142410382236189809152045184737520751953125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanH0) - ((q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanP6) / (13 : Rat))) = N3.frac (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt37 : ((9447793474381983747735048467453258168443436823502147585555134232480705631325209882536859936848339725507983188371623705767891770551385 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (488102571795119600302079010668433559406106150514475927496132944278174855971103370477719809713513142410382236189809152045184737520751953125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (11421681469566984764612974727661823164205313176727890773305308011280618932395700666887088162004605569783535926505080021929758788578955996888281815164785244385 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanH0) + ((q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanP6) / (13 : Rat))) = N3.frac (11421681469566984764612974727661823164205313176727890773305308011280618932395700666887088162004605569783535926505080021929758788578955996888281815164785244385) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((23772884753 : Int) * 1099511627776 - (47545769505 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P02AtanUp - q11EdgeS005G039082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt47 : ((11421681469566984764612974727661823164205313176727890773305308011280618932395700666887088162004605569783535926505080021929758788578955996888281815164785244385 : Int) * 1099511627776 + (1 : Int) * ((77 * 2 ^ 520 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937 : Int) * ((77 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanH0) + ((q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P02AtanUp - q11EdgeS005G039082P02AtanDown)) = N3.frac (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082P02AtanSeries.lo = N3.frac (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9529713c73853a9
  have hBridge52 : q11EdgeS005G039082P02AtanSeries.hi = N3.frac (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dea945b1c94ba723
  have hInt53 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt54 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt55 : (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanH0) - ((q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanP6) / (13 : Rat))) = q11EdgeS005G039082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt58 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt59 : (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanH0) + ((q11EdgeS005G039082P02AtanDown * q11EdgeS005G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P02AtanUp - q11EdgeS005G039082P02AtanDown)) = q11EdgeS005G039082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_60ef7c9b96678daa : q11EdgeS005G039082P02AtanShifted.lo = N3.frac (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c9560bef718015c : q11EdgeS005G039082P02AtanShifted.hi = N3.frac (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanShifted_exact : atanS q11EdgeS005G039082P02AtanReduced = q11EdgeS005G039082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082P02AtanReduced q11EdgeS005G039082P02AtanRatio q11EdgeS005G039082P02AtanIndex q11EdgeS005G039082P02AtanSeries q11EdgeS005G039082P02AtanShifted
    q11EdgeS005G039082P02AtanIndex_exact q11EdgeS005G039082P02AtanRatio_exact q11EdgeS005G039082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P02AtanSeries.lo = N3.frac (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9529713c73853a9
  have hBridge5 : q11EdgeS005G039082P02AtanSeries.hi = N3.frac (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dea945b1c94ba723
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt8 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt9 : ((0 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135 : Int) * 1) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135 : Int) * 1 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082P02AtanSeries.lo) = N3.frac (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : ((0 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937 : Int) * 1) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937 : Int) * 1 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082P02AtanSeries.hi) = N3.frac (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082P02AtanShifted.lo = N3.frac (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60ef7c9b96678daa
  have hBridge17 : q11EdgeS005G039082P02AtanShifted.hi = N3.frac (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c9560bef718015c
  have hInt18 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082P02AtanSeries.lo) = q11EdgeS005G039082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082P02AtanSeries.hi) = q11EdgeS005G039082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b2209db84cf2e575 : q11EdgeS005G039082P02AtanPositive.lo = N3.frac (38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_affc9b4833de44cf : q11EdgeS005G039082P02AtanPositive.hi = N3.frac (38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P02AtanPositive_exact : atanP q11EdgeS005G039082P02AtanMagnitude = q11EdgeS005G039082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082P02AtanMagnitude q11EdgeS005G039082P02AtanReduced q11EdgeS005G039082P02AtanShifted q11EdgeS005G039082P02AtanPositive
    q11EdgeS005G039082P02AtanReduced_exact q11EdgeS005G039082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P02AtanMagnitude = N3.frac (21575542430987531220662099) (932983100370150000000000) := by simp only [q11EdgeS005G039082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 932983100370150000000000 < (21575542430987531220662099 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082P02AtanShifted.lo = N3.frac (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60ef7c9b96678daa
  have hBridge24 : q11EdgeS005G039082P02AtanShifted.hi = N3.frac (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c9560bef718015c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((77 * 2 ^ 520 : Nat) : Int) - (11421681469807359402987306129478206150899386982270532830290510789896774018286854290776210114753869139719424808284386695626107098541905491015587013133369587937 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071 : Int) * 100000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P02AtanShifted.hi) = N3.frac (38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((77 * 2 ^ 520 : Nat) : Int) - (11421681469566984689445178671213404717685145533789122624764960832051326097991227248048160342454686516214685230624056090730894415348346581929832236968984463135 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297 : Int) * 200000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P02AtanShifted.lo) = N3.frac (38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082P02AtanPositive.lo = N3.frac (38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2209db84cf2e575
  have hBridge46 : q11EdgeS005G039082P02AtanPositive.hi = N3.frac (38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_affc9b4833de44cf
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P02AtanShifted.hi) = q11EdgeS005G039082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P02AtanShifted.lo) = q11EdgeS005G039082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082P02AtanValue_exact : atanI q11EdgeS005G039082P02AtanArgument = q11EdgeS005G039082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082P02AtanArgument q11EdgeS005G039082P02AtanMagnitude q11EdgeS005G039082P02AtanPositive q11EdgeS005G039082P02AtanValue
    q11EdgeS005G039082P02AtanMagnitude_exact q11EdgeS005G039082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P02AtanArgument = N3.frac (-21575542430987531220662099) (932983100370150000000000) := by simp only [q11EdgeS005G039082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-21575542430987531220662099 : Int) * 1 < (0 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G039082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P02AtanPositive.lo = N3.frac (38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2209db84cf2e575
  have hBridge10 : q11EdgeS005G039082P02AtanPositive.hi = N3.frac (38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_affc9b4833de44cf
  have hBridge11 : (-q11EdgeS005G039082P02AtanPositive.hi) = N3.frac (-38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt13 : (-1679592659138 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (-38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20544826034252678469313221946439474461654557841827850398135640735738744333807220528586364204705097358478749117440632690782346683415770886208543959920386033283090143435030528 rfl
  have hInt14 : (-38502834134701012219466672069707283126050991252260901766040124584380259760629106713490049913774465532369531693840705562043444746977134574895475010881545175457711003734145297 : Int) * 1099511627776 < ((-1679592659138 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4660281646547613929788338719133039010413585912703748480885702798601485898508773544014815506204364651583078350341579855988626191987546640302085702517809166716909856564969471 rfl
  have hBridge15 : (rdn (-q11EdgeS005G039082P02AtanPositive.hi)) = N3.frac (-1679592659138) 1099511627776 := root129_rdn_cert (-1679592659138 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G039082P02AtanPositive.lo) = N3.frac (-38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((-1679592659136 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (-38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20544834054733915109889352634837191134598974107398830022588169348092527933496575744505782762032669218892642485736237640760740043157707971341768390341848300853737190173179903 rfl
  have hInt19 : (-38502834134678088300278782874471082430693834751224774828188226748350917661286373210279861349940920666423874697257943739654953858082441298084075478672689491297867511183673071 : Int) * 1099511627776 ≤ (-1679592659136 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4660273626066377289212208030735322337469169647132768856433174186247702298819418328095396948876792791169184982045974906010232832245609555168861272096346899146262809826820096 rfl
  have hBridge20 : (rup (-q11EdgeS005G039082P02AtanPositive.lo)) = N3.frac (-1679592659136) 1099511627776 := root129_rup_cert (-1679592659136 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P02AtanValue.lo = N3.frac (-839796329569) (549755813888) := by simp only [q11EdgeS005G039082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G039082P02AtanValue.hi = N3.frac (-26243635299) (17179869184) := by simp only [q11EdgeS005G039082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1679592659138 : Int) * 549755813888 = (-839796329569 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G039082P02AtanPositive.hi)) = q11EdgeS005G039082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1679592659136 : Int) * 17179869184 = (-26243635299 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G039082P02AtanPositive.lo)) = q11EdgeS005G039082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G039082P02 : EV := ⟨⟨((121825561473 : Rat) / 137438953472), ((487302245893 : Rat) / 549755813888)⟩, ⟨((-14779273933 : Rat) / 34359738368), ((-472936765855 : Rat) / 1099511627776)⟩, ⟨((-839796329569 : Rat) / 549755813888), ((-26243635299 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS005G039082P02AtU_exact : edge q11EdgeS005G039082P02U q11EdgeS005G039082Y = q11EdgeS005G039082P02 := by
  refine q11Edge082_exact q11EdgeS005G039082P02U q11EdgeS005G039082Y q11EdgeS005G039082P02LogArgument q11EdgeS005G039082P02AtanArgument q11EdgeS005G039082P02LogValue q11EdgeS005G039082P02AtanValue q11EdgeS005G039082P02
    q11EdgeS005G039082P02LogArgument_exact q11EdgeS005G039082P02AtanArgument_exact q11EdgeS005G039082P02LogValue_exact q11EdgeS005G039082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P02U = N3.frac (-21575542430987531220662099) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (33202592173158307014245000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-21575542430987531220662099 : Int) * 1 < (0 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G039082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082P02LogValue.lo = N3.frac (-14779273933) (17179869184) := by simp only [q11EdgeS005G039082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082P02LogValue.hi = N3.frac (-472936765855) (549755813888) := by simp only [q11EdgeS005G039082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-14779273933 : Int) * (34359738368 : Int) = (-14779273933 : Int) * 2 * 17179869184 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.lo) = N3.frac (-14779273933) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-472936765855 : Int) * (1099511627776 : Int) = (-472936765855 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.hi) = N3.frac (-472936765855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082P02AtanValue.lo = N3.frac (-839796329569) (549755813888) := by simp only [q11EdgeS005G039082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082P02AtanValue.hi = N3.frac (-26243635299) (17179869184) := by simp only [q11EdgeS005G039082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-472936765855 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1572448393631 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1572448393631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-21575542430987531220662099 : Int) * (-1572448393631 : Int) * (36506636166691967400168878369669120000 : Int) = (33926427037323824144920578168794691469 : Int) * 33202592173158307014245000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.hi) - (1 : Rat))) = N3.frac (33926427037323824144920578168794691469) (36506636166691967400168878369669120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (-839796329569 : Int) * (28520809505228099531381936226304 : Int) = (-1224243411313684211390570859375 : Int) * 6640518434631661402849 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082P02AtanValue.lo) = N3.frac (-1224243411313684211390570859375) (28520809505228099531381936226304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2808202782053228261551452182282240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((33926427037323824144920578168794691469 : Int) * 28520809505228099531381936226304 + (-1224243411313684211390570859375 : Int) * 36506636166691967400168878369669120000) * (2808202782053228261551452182282240000 : Int) = (2489184266987869873410819036061130113 : Int) * 36506636166691967400168878369669120000 * 28520809505228099531381936226304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P02AtanValue.lo)) = N3.frac (2489184266987869873410819036061130113) (2808202782053228261551452182282240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-14779273933 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-49139012301 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.lo) - (1 : Rat)) = N3.frac (-49139012301) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1140832380209123981255277449052160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-21575542430987531220662099 : Int) * (-49139012301 : Int) * (1140832380209123981255277449052160000 : Int) = (1060200844917043740229736428125479799 : Int) * 33202592173158307014245000 * 34359738368 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.lo) - (1 : Rat))) = N3.frac (1060200844917043740229736428125479799) (1140832380209123981255277449052160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (891275297038378110355685507072 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (-26243635299 : Int) * (891275297038378110355685507072 : Int) = (-38257606603507075790507578125 : Int) * 6640518434631661402849 * 17179869184 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082P02AtanValue.hi) = N3.frac (-38257606603507075790507578125) (891275297038378110355685507072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1140832380209123981255277449052160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (891275297038378110355685507072 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (87756336939163383173482880696320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1060200844917043740229736428125479799 : Int) * 891275297038378110355685507072 + (-38257606603507075790507578125 : Int) * 1140832380209123981255277449052160000) * (87756336939163383173482880696320000 : Int) = (77787008343427283324452825240421523 : Int) * 1140832380209123981255277449052160000 * 891275297038378110355685507072 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P02AtanValue.hi)) = N3.frac (77787008343427283324452825240421523) (87756336939163383173482880696320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2808202782053228261551452182282240000 : Nat) := by decide +kernel
  have hInt79 : (974604491784 : Int) * 2808202782053228261551452182282240000 ≤ (2489184266987869873410819036061130113 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2489184266987869873410819036061130113 : Int) * 1099511627776 < ((974604491784 : Int)+1) * 2808202782053228261551452182282240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P02AtanValue.lo))) = N3.frac (974604491784) 1099511627776 := root129_rdn_cert (974604491784 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (87756336939163383173482880696320000 : Nat) := by decide +kernel
  have hInt83 : ((974604491786 : Int)-1) * 87756336939163383173482880696320000 < (77787008343427283324452825240421523 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (77787008343427283324452825240421523 : Int) * 1099511627776 ≤ (974604491786 : Int) * 87756336939163383173482880696320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P02AtanValue.hi))) = N3.frac (974604491786) 1099511627776 := root129_rup_cert (974604491786 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082P02.g.lo = N3.frac (121825561473) (137438953472) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (974604491784 : Int) * 137438953472 = (121825561473 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P02AtanValue.lo))) = q11EdgeS005G039082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082P02.g.hi = N3.frac (487302245893) (549755813888) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (974604491786 : Int) * 549755813888 = (487302245893 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P02AtanValue.hi))) = q11EdgeS005G039082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082P02.l.lo = N3.frac (-14779273933) (34359738368) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-14779273933 : Int) * 34359738368 = (-14779273933 : Int) * 34359738368 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.lo) = q11EdgeS005G039082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082P02.l.hi = N3.frac (-472936765855) (1099511627776) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-472936765855 : Int) * 1099511627776 = (-472936765855 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P02LogValue.hi) = q11EdgeS005G039082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082P02.a.lo = N3.frac (-839796329569) (549755813888) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-839796329569 : Int) * 549755813888 = (-839796329569 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082P02AtanValue.lo = q11EdgeS005G039082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082P02.a.hi = N3.frac (-26243635299) (17179869184) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-26243635299 : Int) * 17179869184 = (-26243635299 : Int) * 17179869184 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082P02AtanValue.hi = q11EdgeS005G039082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082P02_exact : edge (q11EdgeS005G039082X - pinnedEdge 2) q11EdgeS005G039082Y = q11EdgeS005G039082P02 := by
  rw [q11EdgeS005G039082P02U_exact]
  exact q11EdgeS005G039082P02AtU_exact

end Li2Lean.P0.Q11Data
end
