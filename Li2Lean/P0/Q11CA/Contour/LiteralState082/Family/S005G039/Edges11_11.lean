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

def q11EdgeS005G039082F02U : Rat := ((78032234088487389822072901 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082F02LogArgument : Rat := ((6089900014306069722509507120327658830094832558555801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082F02AtanArgument : Rat := ((78032234088487389822072901 : Rat) / 932983100370150000000000)
theorem q11EdgeS005G039082F02U_exact : q11EdgeS005G039082X + frequencyEdge 2 = q11EdgeS005G039082F02U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 2 + (5 : Int) * 33202592173158307014245000) * (33202592173158307014245000 : Int) = (78032234088487389822072901 : Int) * 33202592173158307014245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X + frequencyEdge 2) = N3.frac (78032234088487389822072901) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082F02U = N3.frac (78032234088487389822072901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78032234088487389822072901 : Int) * 33202592173158307014245000 = (78032234088487389822072901 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X + frequencyEdge 2) = q11EdgeS005G039082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082F02LogArgument_exact : q11EdgeS005G039082F02U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082F02LogArgument := by
  have hBridge1 : q11EdgeS005G039082F02U = N3.frac (78032234088487389822072901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78032234088487389822072901 : Int) * (78032234088487389822072901 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (6089029556840493425120440109305158830094832558555801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F02U * q11EdgeS005G039082F02U) = N3.frac (6089029556840493425120440109305158830094832558555801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02U ^ 2) = (q11EdgeS005G039082F02U * q11EdgeS005G039082F02U) := pow_two q11EdgeS005G039082F02U
  have hBridge8 : (q11EdgeS005G039082F02U ^ 2) = N3.frac (6089029556840493425120440109305158830094832558555801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6089029556840493425120440109305158830094832558555801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (6089900014306069722509507120327658830094832558555801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082F02U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (6089900014306069722509507120327658830094832558555801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082F02LogArgument = N3.frac (6089900014306069722509507120327658830094832558555801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6089900014306069722509507120327658830094832558555801 : Int) * 1102412127017073268393229134119529166632920025000000 = (6089900014306069722509507120327658830094832558555801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082F02U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082F02AtanArgument_exact : q11EdgeS005G039082F02U / q11EdgeS005G039082Y = q11EdgeS005G039082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G039082F02U = N3.frac (78032234088487389822072901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78032234088487389822072901 : Int) * 6640518434631661402849 * (932983100370150000000000 : Int) = (78032234088487389822072901 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F02U / q11EdgeS005G039082Y) = N3.frac (78032234088487389822072901) (932983100370150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082F02AtanArgument = N3.frac (78032234088487389822072901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (78032234088487389822072901 : Int) * 932983100370150000000000 = (78032234088487389822072901 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082F02U / q11EdgeS005G039082Y) = q11EdgeS005G039082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082F02LogK : Int := 3
def q11EdgeS005G039082F02LogDown : Rat := ((94904331171 : Rat) / 137438953472)
def q11EdgeS005G039082F02LogUp : Rat := ((759234649369 : Rat) / 1099511627776)
def q11EdgeS005G039082F02LogY : Rat := ((-42534622301 : Rat) / 232343284643)
theorem q11EdgeS005G039082F02LogK_exact : logRed q11EdgeS005G039082F02LogArgument = q11EdgeS005G039082F02LogK := by
  have hBridge1 : q11EdgeS005G039082F02LogArgument = N3.frac (6089900014306069722509507120327658830094832558555801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (54279588546382395200304416550807792897142693084201 : Int) * 6089900014306069722509507120327658830094832558555801 + (-299849084533902558281906046624324166686751620093402 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082F02LogArgument.num = (6089900014306069722509507120327658830094832558555801 : Int) ∧ q11EdgeS005G039082F02LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (54279588546382395200304416550807792897142693084201) (-299849084533902558281906046624324166686751620093402) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 172 ≤ 6089900014306069722509507120327658830094832558555801 := by decide +kernel
  have hInt6 : (6089900014306069722509507120327658830094832558555801 : Nat) < 2 ^ (172 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6089900014306069722509507120327658830094832558555801 = 172 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 169 ≤ 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hInt9 : (1102412127017073268393229134119529166632920025000000 : Nat) < 2 ^ (169 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1102412127017073268393229134119529166632920025000000 = 169 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8819297016136586147145833072956233333063360200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6089900014306069722509507120327658830094832558555801 : Int) * 1 * (8819297016136586147145833072956233333063360200000000 : Int) = (6089900014306069722509507120327658830094832558555801 : Int) * 1102412127017073268393229134119529166632920025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F02LogArgument / pow2z (3 : Int)) = N3.frac (6089900014306069722509507120327658830094832558555801) (8819297016136586147145833072956233333063360200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8819297016136586147145833072956233333063360200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (6089900014306069722509507120327658830094832558555801 : Int) * 3 ≤ (4 : Int) * 8819297016136586147145833072956233333063360200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G039082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (8819297016136586147145833072956233333063360200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 8819297016136586147145833072956233333063360200000000 ≤ (6089900014306069722509507120327658830094832558555801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (172 : Int) - 169 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6089900014306069722509507120327658830094832558555801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G039082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G039082F02LogDown_exact : rdn (q11EdgeS005G039082F02LogArgument / pow2z q11EdgeS005G039082F02LogK) = q11EdgeS005G039082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G039082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F02LogArgument = N3.frac (6089900014306069722509507120327658830094832558555801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8819297016136586147145833072956233333063360200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6089900014306069722509507120327658830094832558555801 : Int) * 1 * (8819297016136586147145833072956233333063360200000000 : Int) = (6089900014306069722509507120327658830094832558555801 : Int) * 1102412127017073268393229134119529166632920025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F02LogArgument / pow2z q11EdgeS005G039082F02LogK) = N3.frac (6089900014306069722509507120327658830094832558555801) (8819297016136586147145833072956233333063360200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8819297016136586147145833072956233333063360200000000 : Nat) := by decide +kernel
  have hInt17 : (759234649368 : Int) * 8819297016136586147145833072956233333063360200000000 ≤ (6089900014306069722509507120327658830094832558555801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6089900014306069722509507120327658830094832558555801 : Int) * 1099511627776 < ((759234649368 : Int)+1) * 8819297016136586147145833072956233333063360200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G039082F02LogArgument / pow2z q11EdgeS005G039082F02LogK)) = N3.frac (759234649368) 1099511627776 := root129_rdn_cert (759234649368 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082F02LogDown = N3.frac (94904331171) (137438953472) := by simp only [q11EdgeS005G039082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (759234649368 : Int) * 137438953472 = (94904331171 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G039082F02LogArgument / pow2z q11EdgeS005G039082F02LogK)) = q11EdgeS005G039082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082F02LogUp_exact : rup (q11EdgeS005G039082F02LogArgument / pow2z q11EdgeS005G039082F02LogK) = q11EdgeS005G039082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G039082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F02LogArgument = N3.frac (6089900014306069722509507120327658830094832558555801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8819297016136586147145833072956233333063360200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6089900014306069722509507120327658830094832558555801 : Int) * 1 * (8819297016136586147145833072956233333063360200000000 : Int) = (6089900014306069722509507120327658830094832558555801 : Int) * 1102412127017073268393229134119529166632920025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F02LogArgument / pow2z q11EdgeS005G039082F02LogK) = N3.frac (6089900014306069722509507120327658830094832558555801) (8819297016136586147145833072956233333063360200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8819297016136586147145833072956233333063360200000000 : Nat) := by decide +kernel
  have hInt17 : ((759234649369 : Int)-1) * 8819297016136586147145833072956233333063360200000000 < (6089900014306069722509507120327658830094832558555801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6089900014306069722509507120327658830094832558555801 : Int) * 1099511627776 ≤ (759234649369 : Int) * 8819297016136586147145833072956233333063360200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G039082F02LogArgument / pow2z q11EdgeS005G039082F02LogK)) = N3.frac (759234649369) 1099511627776 := root129_rup_cert (759234649369 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082F02LogUp = N3.frac (759234649369) (1099511627776) := by simp only [q11EdgeS005G039082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (759234649369 : Int) * 1099511627776 = (759234649369 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G039082F02LogArgument / pow2z q11EdgeS005G039082F02LogK)) = q11EdgeS005G039082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082F02LogY_exact : logCoordinate q11EdgeS005G039082F02LogDown = q11EdgeS005G039082F02LogY := by
  have hBridge1 : q11EdgeS005G039082F02LogDown = N3.frac (94904331171) (137438953472) := by simp only [q11EdgeS005G039082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((94904331171 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-42534622301 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082F02LogDown - (1 : Rat)) = N3.frac (-42534622301) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((94904331171 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (232343284643 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082F02LogDown + (1 : Rat)) = N3.frac (232343284643) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-42534622301 : Int) * 137438953472 * (232343284643 : Int) = (-42534622301 : Int) * 137438953472 * (232343284643 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082F02LogDown - (1 : Rat)) / (q11EdgeS005G039082F02LogDown + (1 : Rat))) = N3.frac (-42534622301) (232343284643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082F02LogDown = ((q11EdgeS005G039082F02LogDown - (1 : Rat)) / (q11EdgeS005G039082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082F02LogDown = N3.frac (-42534622301) (232343284643) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-42534622301 : Int) * 232343284643 = (-42534622301 : Int) * 232343284643 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082F02LogDown = q11EdgeS005G039082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082F02LogH0 : Rat := ((1606675090408704078445617913938420129350571340424181470141381449028425869316533440035029995055415008945671058471895372 : Rat) / 1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785)
def q11EdgeS005G039082F02LogH1 : Rat := ((10011050423668267957234496436067005880711331832208412483005018980814155424170796343766483112387 : Rat) / 29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465)
def q11EdgeS005G039082F02LogH2 : Rat := ((111701675081264304263596344970566340594447287445957666713080063924648032 : Rat) / 545109796575727305528310534057412565883151527984120626580434138853426785)
def q11EdgeS005G039082F02LogH3 : Rat := ((296233087934366360292465517674176370484572181535 : Rat) / 2019545924121979978499777074483411254779836727493)
def q11EdgeS005G039082F02LogH4 : Rat := ((610100167954277854823348 : Rat) / 5344356789951113844107451)
def q11EdgeS005G039082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082F02LogP1 : Rat := ((1809194094288726534601 : Rat) / 53983401918698119637449)
def q11EdgeS005G039082F02LogP2 : Rat := ((3273183270809205518445794704770702450229201 : Rat) / 2914207682715699824675002993482555923203227601)
def q11EdgeS005G039082F02LogP3 : Rat := ((5921823843072672087699048269398488385755920196306070882907083801 : Rat) / 157318844610599510974981395110364376878254409230626443457556750029849)
def q11EdgeS005G039082F02LogP4 : Rat := ((10713728724305248830591716830103232286666456371059317385800221050692302044537433098401 : Rat) / 8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201)
def q11EdgeS005G039082F02LogP5 : Rat := ((19383214735824548204730787630514923379997862749647332504425994285021675859507408444813690264219198964273001 : Rat) / 458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249)
def q11EdgeS005G039082F02LogP6 : Rat := ((35067997628383991252318903332594249744646500848006371340353837269425472451581316258687725535528013828644211794862765986036607601 : Rat) / 24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801)
theorem q11EdgeS005G039082F02LogH6_exact : hsum (q11EdgeS005G039082F02LogY ^ 2) 6 0 = q11EdgeS005G039082F02LogH6 := by
  have hBridge1 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge8 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082F02LogH5_exact : hsum (q11EdgeS005G039082F02LogY ^ 2) 5 1 = q11EdgeS005G039082F02LogH5 := by
  have hBridge1 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge8 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1809194094288726534601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 53983401918698119637449 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH6)) = q11EdgeS005G039082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 5 0 q11EdgeS005G039082F02LogH6 q11EdgeS005G039082F02LogH5 q11EdgeS005G039082F02LogH6_exact hBridge32
theorem q11EdgeS005G039082F02LogH4_exact : hsum (q11EdgeS005G039082F02LogY ^ 2) 4 2 = q11EdgeS005G039082F02LogH4 := by
  have hBridge1 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge8 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F02LogH4 = N3.frac (610100167954277854823348) (5344356789951113844107451) := by simp only [q11EdgeS005G039082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (593817421105679316011939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1809194094288726534601 : Int) * (1 : Int) * (593817421105679316011939 : Int) = (1809194094288726534601 : Int) * 53983401918698119637449 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH5) = N3.frac (1809194094288726534601) (593817421105679316011939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (593817421105679316011939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5344356789951113844107451 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 593817421105679316011939 + (1809194094288726534601 : Int) * 9) * (5344356789951113844107451 : Int) = (610100167954277854823348 : Int) * 9 * 593817421105679316011939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH5)) = N3.frac (610100167954277854823348) (5344356789951113844107451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5344356789951113844107451 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5344356789951113844107451 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (610100167954277854823348 : Int) * 5344356789951113844107451 = (610100167954277854823348 : Int) * 5344356789951113844107451 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH5)) = q11EdgeS005G039082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 4 1 q11EdgeS005G039082F02LogH5 q11EdgeS005G039082F02LogH4 q11EdgeS005G039082F02LogH5_exact hBridge32
theorem q11EdgeS005G039082F02LogH3_exact : hsum (q11EdgeS005G039082F02LogY ^ 2) 3 3 = q11EdgeS005G039082F02LogH3 := by
  have hBridge1 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge8 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F02LogH3 = N3.frac (296233087934366360292465517674176370484572181535) (2019545924121979978499777074483411254779836727493) := by simp only [q11EdgeS005G039082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F02LogH4 = N3.frac (610100167954277854823348) (5344356789951113844107451) := by simp only [q11EdgeS005G039082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5344356789951113844107451 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (288506560588854282642825296354773036397119532499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1809194094288726534601 : Int) * (610100167954277854823348 : Int) * (288506560588854282642825296354773036397119532499 : Int) = (1103789620787439664234317331343333441064664148 : Int) * 53983401918698119637449 * 5344356789951113844107451 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH4) = N3.frac (1103789620787439664234317331343333441064664148) (288506560588854282642825296354773036397119532499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (288506560588854282642825296354773036397119532499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2019545924121979978499777074483411254779836727493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 288506560588854282642825296354773036397119532499 + (1103789620787439664234317331343333441064664148 : Int) * 7) * (2019545924121979978499777074483411254779836727493 : Int) = (296233087934366360292465517674176370484572181535 : Int) * 7 * 288506560588854282642825296354773036397119532499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH4)) = N3.frac (296233087934366360292465517674176370484572181535) (2019545924121979978499777074483411254779836727493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2019545924121979978499777074483411254779836727493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2019545924121979978499777074483411254779836727493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (296233087934366360292465517674176370484572181535 : Int) * 2019545924121979978499777074483411254779836727493 = (296233087934366360292465517674176370484572181535 : Int) * 2019545924121979978499777074483411254779836727493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH4)) = q11EdgeS005G039082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 3 2 q11EdgeS005G039082F02LogH4 q11EdgeS005G039082F02LogH3 q11EdgeS005G039082F02LogH4_exact hBridge32
theorem q11EdgeS005G039082F02LogH2_exact : hsum (q11EdgeS005G039082F02LogY ^ 2) 2 4 = q11EdgeS005G039082F02LogH2 := by
  have hBridge1 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge8 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F02LogH2 = N3.frac (111701675081264304263596344970566340594447287445957666713080063924648032) (545109796575727305528310534057412565883151527984120626580434138853426785) := by simp only [q11EdgeS005G039082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F02LogH3 = N3.frac (296233087934366360292465517674176370484572181535) (2019545924121979978499777074483411254779836727493) := by simp only [q11EdgeS005G039082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2019545924121979978499777074483411254779836727493 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (109021959315145461105662106811482513176630305596824125316086827770685357 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1809194094288726534601 : Int) * (296233087934366360292465517674176370484572181535 : Int) * (109021959315145461105662106811482513176630305596824125316086827770685357 : Int) = (535943153223768631586847631816765483563396369826708279398647230792535 : Int) * 53983401918698119637449 * 2019545924121979978499777074483411254779836727493 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH3) = N3.frac (535943153223768631586847631816765483563396369826708279398647230792535) (109021959315145461105662106811482513176630305596824125316086827770685357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (109021959315145461105662106811482513176630305596824125316086827770685357 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (545109796575727305528310534057412565883151527984120626580434138853426785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 109021959315145461105662106811482513176630305596824125316086827770685357 + (535943153223768631586847631816765483563396369826708279398647230792535 : Int) * 5) * (545109796575727305528310534057412565883151527984120626580434138853426785 : Int) = (111701675081264304263596344970566340594447287445957666713080063924648032 : Int) * 5 * 109021959315145461105662106811482513176630305596824125316086827770685357 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH3)) = N3.frac (111701675081264304263596344970566340594447287445957666713080063924648032) (545109796575727305528310534057412565883151527984120626580434138853426785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (545109796575727305528310534057412565883151527984120626580434138853426785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (545109796575727305528310534057412565883151527984120626580434138853426785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (111701675081264304263596344970566340594447287445957666713080063924648032 : Int) * 545109796575727305528310534057412565883151527984120626580434138853426785 = (111701675081264304263596344970566340594447287445957666713080063924648032 : Int) * 545109796575727305528310534057412565883151527984120626580434138853426785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH3)) = q11EdgeS005G039082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 2 3 q11EdgeS005G039082F02LogH3 q11EdgeS005G039082F02LogH2 q11EdgeS005G039082F02LogH3_exact hBridge32
theorem q11EdgeS005G039082F02LogH1_exact : hsum (q11EdgeS005G039082F02LogY ^ 2) 1 5 = q11EdgeS005G039082F02LogH1 := by
  have hBridge1 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge8 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F02LogH1 = N3.frac (10011050423668267957234496436067005880711331832208412483005018980814155424170796343766483112387) (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465) := by simp only [q11EdgeS005G039082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F02LogH2 = N3.frac (111701675081264304263596344970566340594447287445957666713080063924648032) (545109796575727305528310534057412565883151527984120626580434138853426785) := by simp only [q11EdgeS005G039082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (545109796575727305528310534057412565883151527984120626580434138853426785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1809194094288726534601 : Int) * (111701675081264304263596344970566340594447287445957666713080063924648032 : Int) * (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 : Int) = (202090010879181586882057844152524669159507836505755590438560733377431017539146189867994555232 : Int) * 53983401918698119637449 * 545109796575727305528310534057412565883151527984120626580434138853426785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH2) = N3.frac (202090010879181586882057844152524669159507836505755590438560733377431017539146189867994555232) (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 + (202090010879181586882057844152524669159507836505755590438560733377431017539146189867994555232 : Int) * 3) * (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 : Int) = (10011050423668267957234496436067005880711331832208412483005018980814155424170796343766483112387 : Int) * 3 * 29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH2)) = N3.frac (10011050423668267957234496436067005880711331832208412483005018980814155424170796343766483112387) (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10011050423668267957234496436067005880711331832208412483005018980814155424170796343766483112387 : Int) * 29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 = (10011050423668267957234496436067005880711331832208412483005018980814155424170796343766483112387 : Int) * 29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH2)) = q11EdgeS005G039082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 1 4 q11EdgeS005G039082F02LogH2 q11EdgeS005G039082F02LogH1 q11EdgeS005G039082F02LogH2_exact hBridge32
theorem q11EdgeS005G039082F02LogH0_exact : hsum (q11EdgeS005G039082F02LogY ^ 2) 0 6 = q11EdgeS005G039082F02LogH0 := by
  have hBridge1 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge8 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F02LogH0 = N3.frac (1606675090408704078445617913938420129350571340424181470141381449028425869316533440035029995055415008945671058471895372) (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785) := by simp only [q11EdgeS005G039082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F02LogH1 = N3.frac (10011050423668267957234496436067005880711331832208412483005018980814155424170796343766483112387) (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465) := by simp only [q11EdgeS005G039082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1809194094288726534601 : Int) * (10011050423668267957234496436067005880711331832208412483005018980814155424170796343766483112387 : Int) * (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 : Int) = (18111933304127284099979707402896681051165121627477329670113470645464498242228569593646556224363516419390687327202587 : Int) * 53983401918698119637449 * 29426881238367259111057315775743443634655471987107970677699374742310173219894950461695465671465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH1) = N3.frac (18111933304127284099979707402896681051165121627477329670113470645464498242228569593646556224363516419390687327202587) (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 + (18111933304127284099979707402896681051165121627477329670113470645464498242228569593646556224363516419390687327202587 : Int) * 1) * (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 : Int) = (1606675090408704078445617913938420129350571340424181470141381449028425869316533440035029995055415008945671058471895372 : Int) * 1 * 1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH1)) = N3.frac (1606675090408704078445617913938420129350571340424181470141381449028425869316533440035029995055415008945671058471895372) (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1606675090408704078445617913938420129350571340424181470141381449028425869316533440035029995055415008945671058471895372 : Int) * 1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 = (1606675090408704078445617913938420129350571340424181470141381449028425869316533440035029995055415008945671058471895372 : Int) * 1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082F02LogY ^ 2) * q11EdgeS005G039082F02LogH1)) = q11EdgeS005G039082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 0 5 q11EdgeS005G039082F02LogH1 q11EdgeS005G039082F02LogH0 q11EdgeS005G039082F02LogH1_exact hBridge32
theorem q11EdgeS005G039082F02LogP0_exact : (q11EdgeS005G039082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082F02LogP0 := by
  have hBridge1 : q11EdgeS005G039082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082F02LogP1_exact : (q11EdgeS005G039082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082F02LogP1 := by
  have hBridge1 : q11EdgeS005G039082F02LogP1 = N3.frac (1809194094288726534601) (53983401918698119637449) := by simp only [q11EdgeS005G039082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge10 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1809194094288726534601 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 1 * 53983401918698119637449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F02LogP0 * (q11EdgeS005G039082F02LogY ^ 2)) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1809194094288726534601 : Int) * 53983401918698119637449 = (1809194094288726534601 : Int) * 53983401918698119637449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F02LogP0 * (q11EdgeS005G039082F02LogY ^ 2)) = q11EdgeS005G039082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 0 q11EdgeS005G039082F02LogP0 q11EdgeS005G039082F02LogP1 q11EdgeS005G039082F02LogP0_exact hBridge19
theorem q11EdgeS005G039082F02LogP2_exact : (q11EdgeS005G039082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082F02LogP2 := by
  have hBridge1 : q11EdgeS005G039082F02LogP2 = N3.frac (3273183270809205518445794704770702450229201) (2914207682715699824675002993482555923203227601) := by simp only [q11EdgeS005G039082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F02LogP1 = N3.frac (1809194094288726534601) (53983401918698119637449) := by simp only [q11EdgeS005G039082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge10 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge9.trans hBridge8
  have hInt11 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2914207682715699824675002993482555923203227601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1809194094288726534601 : Int) * (1809194094288726534601 : Int) * (2914207682715699824675002993482555923203227601 : Int) = (3273183270809205518445794704770702450229201 : Int) * 53983401918698119637449 * 53983401918698119637449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F02LogP1 * (q11EdgeS005G039082F02LogY ^ 2)) = N3.frac (3273183270809205518445794704770702450229201) (2914207682715699824675002993482555923203227601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2914207682715699824675002993482555923203227601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2914207682715699824675002993482555923203227601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3273183270809205518445794704770702450229201 : Int) * 2914207682715699824675002993482555923203227601 = (3273183270809205518445794704770702450229201 : Int) * 2914207682715699824675002993482555923203227601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F02LogP1 * (q11EdgeS005G039082F02LogY ^ 2)) = q11EdgeS005G039082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 1 q11EdgeS005G039082F02LogP1 q11EdgeS005G039082F02LogP2 q11EdgeS005G039082F02LogP1_exact hBridge19
theorem q11EdgeS005G039082F02LogP3_exact : (q11EdgeS005G039082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082F02LogP3 := by
  have hBridge1 : q11EdgeS005G039082F02LogP3 = N3.frac (5921823843072672087699048269398488385755920196306070882907083801) (157318844610599510974981395110364376878254409230626443457556750029849) := by simp only [q11EdgeS005G039082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F02LogP2 = N3.frac (3273183270809205518445794704770702450229201) (2914207682715699824675002993482555923203227601) := by simp only [q11EdgeS005G039082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge10 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge9.trans hBridge8
  have hInt11 : (2914207682715699824675002993482555923203227601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (157318844610599510974981395110364376878254409230626443457556750029849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3273183270809205518445794704770702450229201 : Int) * (1809194094288726534601 : Int) * (157318844610599510974981395110364376878254409230626443457556750029849 : Int) = (5921823843072672087699048269398488385755920196306070882907083801 : Int) * 2914207682715699824675002993482555923203227601 * 53983401918698119637449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F02LogP2 * (q11EdgeS005G039082F02LogY ^ 2)) = N3.frac (5921823843072672087699048269398488385755920196306070882907083801) (157318844610599510974981395110364376878254409230626443457556750029849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157318844610599510974981395110364376878254409230626443457556750029849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (157318844610599510974981395110364376878254409230626443457556750029849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5921823843072672087699048269398488385755920196306070882907083801 : Int) * 157318844610599510974981395110364376878254409230626443457556750029849 = (5921823843072672087699048269398488385755920196306070882907083801 : Int) * 157318844610599510974981395110364376878254409230626443457556750029849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F02LogP2 * (q11EdgeS005G039082F02LogY ^ 2)) = q11EdgeS005G039082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 2 q11EdgeS005G039082F02LogP2 q11EdgeS005G039082F02LogP3 q11EdgeS005G039082F02LogP2_exact hBridge19
theorem q11EdgeS005G039082F02LogP4_exact : (q11EdgeS005G039082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082F02LogP4 := by
  have hBridge1 : q11EdgeS005G039082F02LogP4 = N3.frac (10713728724305248830591716830103232286666456371059317385800221050692302044537433098401) (8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201) := by simp only [q11EdgeS005G039082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F02LogP3 = N3.frac (5921823843072672087699048269398488385755920196306070882907083801) (157318844610599510974981395110364376878254409230626443457556750029849) := by simp only [q11EdgeS005G039082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge10 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge9.trans hBridge8
  have hInt11 : (157318844610599510974981395110364376878254409230626443457556750029849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5921823843072672087699048269398488385755920196306070882907083801 : Int) * (1809194094288726534601 : Int) * (8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201 : Int) = (10713728724305248830591716830103232286666456371059317385800221050692302044537433098401 : Int) * 157318844610599510974981395110364376878254409230626443457556750029849 * 53983401918698119637449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F02LogP3 * (q11EdgeS005G039082F02LogY ^ 2)) = N3.frac (10713728724305248830591716830103232286666456371059317385800221050692302044537433098401) (8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10713728724305248830591716830103232286666456371059317385800221050692302044537433098401 : Int) * 8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201 = (10713728724305248830591716830103232286666456371059317385800221050692302044537433098401 : Int) * 8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F02LogP3 * (q11EdgeS005G039082F02LogY ^ 2)) = q11EdgeS005G039082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 3 q11EdgeS005G039082F02LogP3 q11EdgeS005G039082F02LogP4 q11EdgeS005G039082F02LogP3_exact hBridge19
theorem q11EdgeS005G039082F02LogP5_exact : (q11EdgeS005G039082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082F02LogP5 := by
  have hBridge1 : q11EdgeS005G039082F02LogP5 = N3.frac (19383214735824548204730787630514923379997862749647332504425994285021675859507408444813690264219198964273001) (458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249) := by simp only [q11EdgeS005G039082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F02LogP4 = N3.frac (10713728724305248830591716830103232286666456371059317385800221050692302044537433098401) (8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201) := by simp only [q11EdgeS005G039082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge10 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge9.trans hBridge8
  have hInt11 : (8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10713728724305248830591716830103232286666456371059317385800221050692302044537433098401 : Int) * (1809194094288726534601 : Int) * (458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249 : Int) = (19383214735824548204730787630514923379997862749647332504425994285021675859507408444813690264219198964273001 : Int) * 8492606417999208978660119992999550832512401727881088218672258222888938880200562903808215201 * 53983401918698119637449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F02LogP4 * (q11EdgeS005G039082F02LogY ^ 2)) = N3.frac (19383214735824548204730787630514923379997862749647332504425994285021675859507408444813690264219198964273001) (458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19383214735824548204730787630514923379997862749647332504425994285021675859507408444813690264219198964273001 : Int) * 458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249 = (19383214735824548204730787630514923379997862749647332504425994285021675859507408444813690264219198964273001 : Int) * 458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F02LogP4 * (q11EdgeS005G039082F02LogY ^ 2)) = q11EdgeS005G039082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 4 q11EdgeS005G039082F02LogP4 q11EdgeS005G039082F02LogP5 q11EdgeS005G039082F02LogP4_exact hBridge19
theorem q11EdgeS005G039082F02LogP6_exact : (q11EdgeS005G039082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082F02LogP6 := by
  have hBridge1 : q11EdgeS005G039082F02LogP6 = N3.frac (35067997628383991252318903332594249744646500848006371340353837269425472451581316258687725535528013828644211794862765986036607601) (24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801) := by simp only [q11EdgeS005G039082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F02LogP5 = N3.frac (19383214735824548204730787630514923379997862749647332504425994285021675859507408444813690264219198964273001) (458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249) := by simp only [q11EdgeS005G039082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge10 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge9.trans hBridge8
  have hInt11 : (458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19383214735824548204730787630514923379997862749647332504425994285021675859507408444813690264219198964273001 : Int) * (1809194094288726534601 : Int) * (24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801 : Int) = (35067997628383991252318903332594249744646500848006371340353837269425472451581316258687725535528013828644211794862765986036607601 : Int) * 458459785600166463014614201020353087532296167040895855835863774425097076789121174730557991004632465375549890662249 * 53983401918698119637449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F02LogP5 * (q11EdgeS005G039082F02LogY ^ 2)) = N3.frac (35067997628383991252318903332594249744646500848006371340353837269425472451581316258687725535528013828644211794862765986036607601) (24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35067997628383991252318903332594249744646500848006371340353837269425472451581316258687725535528013828644211794862765986036607601 : Int) * 24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801 = (35067997628383991252318903332594249744646500848006371340353837269425472451581316258687725535528013828644211794862765986036607601 : Int) * 24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F02LogP5 * (q11EdgeS005G039082F02LogY ^ 2)) = q11EdgeS005G039082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02LogY ^ 2) 5 q11EdgeS005G039082F02LogP5 q11EdgeS005G039082F02LogP6 q11EdgeS005G039082F02LogP5_exact hBridge19
def q11EdgeS005G039082F02LogPositive : QI := ⟨((234901181663 : Rat) / 137438953472), ((1879209454487 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082F02LogPositive_exact : logPos q11EdgeS005G039082F02LogArgument q11EdgeS005G039082F02LogK = q11EdgeS005G039082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082F02LogArgument q11EdgeS005G039082F02LogK q11EdgeS005G039082F02LogDown q11EdgeS005G039082F02LogUp q11EdgeS005G039082F02LogY q11EdgeS005G039082F02LogH0 q11EdgeS005G039082F02LogP6 q11EdgeS005G039082F02LogPositive
    q11EdgeS005G039082F02LogDown_exact q11EdgeS005G039082F02LogUp_exact q11EdgeS005G039082F02LogY_exact q11EdgeS005G039082F02LogH0_exact q11EdgeS005G039082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F02LogDown = N3.frac (94904331171) (137438953472) := by simp only [q11EdgeS005G039082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082F02LogUp = N3.frac (759234649369) (1099511627776) := by simp only [q11EdgeS005G039082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082F02LogY = N3.frac (-42534622301) (232343284643) := by simp only [q11EdgeS005G039082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082F02LogH0 = N3.frac (1606675090408704078445617913938420129350571340424181470141381449028425869316533440035029995055415008945671058471895372) (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785) := by simp only [q11EdgeS005G039082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082F02LogP6 = N3.frac (35067997628383991252318903332594249744646500848006371340353837269425472451581316258687725535528013828644211794862765986036607601) (24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801) := by simp only [q11EdgeS005G039082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (94904331171 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (232343284643 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-42534622301 : Int) * 1 < (0 : Int) * 232343284643 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G039082F02LogY) = N3.frac (42534622301) (232343284643) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-42534622301) (232343284643))
  have hInt18 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-42534622301 : Int) * (1606675090408704078445617913938420129350571340424181470141381449028425869316533440035029995055415008945671058471895372 : Int) * (369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755 : Int) = (-68339318130959255699562633137930223574582116383497851959546569004792177763956334886526233048887974970310654701088955871609890972 : Int) * 232343284643 * 1588563157104576794345638206535523448299406218796704140471267978382961371074304870441383438831051492526280371144692785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogH0) = N3.frac (-68339318130959255699562633137930223574582116383497851959546569004792177763956334886526233048887974970310654701088955871609890972) (369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-68339318130959255699562633137930223574582116383497851959546569004792177763956334886526233048887974970310654701088955871609890972 : Int) * (369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755 : Int) = (-136678636261918511399125266275860447149164232766995703919093138009584355527912669773052466097775949940621309402177911743219781944 : Int) * 1 * 369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogH0)) = N3.frac (-136678636261918511399125266275860447149164232766995703919093138009584355527912669773052466097775949940621309402177911743219781944) (369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5750314804514621803605196364459619954905165731304865213230541968757441512903817829563664590290557655574858203728531213908845180680774189623567565043 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42534622301 : Int) * (35067997628383991252318903332594249744646500848006371340353837269425472451581316258687725535528013828644211794862765986036607601 : Int) * (5750314804514621803605196364459619954905165731304865213230541968757441512903817829563664590290557655574858203728531213908845180680774189623567565043 : Int) = (1491604033975676824912272543654426595373004610331227213803501587951029645996491797251712815558437024806086483604337043344216944267880709901 : Int) * 232343284643 * 24749218869613954799930534803425977556133114494117560090581102531518804671527438795138668372339929103181152377888616892091722862390962801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) = N3.frac (1491604033975676824912272543654426595373004610331227213803501587951029645996491797251712815558437024806086483604337043344216944267880709901) (5750314804514621803605196364459619954905165731304865213230541968757441512903817829563664590290557655574858203728531213908845180680774189623567565043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (232343284643 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-42534622301 : Int) * (-42534622301 : Int) * (53983401918698119637449 : Int) = (1809194094288726534601 : Int) * 232343284643 * 232343284643 := by decide +kernel
  have hBridge37 : (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) = N3.frac (1809194094288726534601) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G039082F02LogY ^ 2) = (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogY) := pow_two q11EdgeS005G039082F02LogY
  have hBridge39 : (q11EdgeS005G039082F02LogY ^ 2) = N3.frac (1809194094288726534601) (53983401918698119637449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 53983401918698119637449 - (1809194094288726534601 : Int) * 1) * (53983401918698119637449 : Int) = (52174207824409393102848 : Int) * 1 * 53983401918698119637449 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2)) = N3.frac (52174207824409393102848) (53983401918698119637449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5750314804514621803605196364459619954905165731304865213230541968757441512903817829563664590290557655574858203728531213908845180680774189623567565043 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (53983401918698119637449 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5557599354675113444777322019366214460752855063599700792704849297328786213672939317612648183711041641900777873550792960635637616709746755538293620736 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (52174207824409393102848 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1491604033975676824912272543654426595373004610331227213803501587951029645996491797251712815558437024806086483604337043344216944267880709901 : Int) * 53983401918698119637449 * (5557599354675113444777322019366214460752855063599700792704849297328786213672939317612648183711041641900777873550792960635637616709746755538293620736 : Int) = (1491604033975676824912272543654426595373004610331227213803501587951029645996491797251712815558437024806086483604337043344216944267880709901 : Int) * 5750314804514621803605196364459619954905165731304865213230541968757441512903817829563664590290557655574858203728531213908845180680774189623567565043 * (52174207824409393102848 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) / ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2))) = N3.frac (1491604033975676824912272543654426595373004610331227213803501587951029645996491797251712815558437024806086483604337043344216944267880709901) (5557599354675113444777322019366214460752855063599700792704849297328786213672939317612648183711041641900777873550792960635637616709746755538293620736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5557599354675113444777322019366214460752855063599700792704849297328786213672939317612648183711041641900777873550792960635637616709746755538293620736 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2778799677337556722388661009683107230376427531799850396352424648664393106836469658806324091855520820950388936775396480317818808354873377769146810368 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1491604033975676824912272543654426595373004610331227213803501587951029645996491797251712815558437024806086483604337043344216944267880709901 : Int) * (2778799677337556722388661009683107230376427531799850396352424648664393106836469658806324091855520820950388936775396480317818808354873377769146810368 : Int) = (1491604033975676824912272543654426595373004610331227213803501587951029645996491797251712815558437024806086483604337043344216944267880709901 : Int) * 1 * 5557599354675113444777322019366214460752855063599700792704849297328786213672939317612648183711041641900777873550792960635637616709746755538293620736 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) / ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2)))) = N3.frac (1491604033975676824912272543654426595373004610331227213803501587951029645996491797251712815558437024806086483604337043344216944267880709901) (2778799677337556722388661009683107230376427531799850396352424648664393106836469658806324091855520820950388936775396480317818808354873377769146810368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G039082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G039082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G039082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G039082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((759234649369 : Int) * 137438953472 - (94904331171 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G039082F02LogUp - q11EdgeS005G039082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (759234649368 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (94904331171 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (759234649368 : Int) = (1 : Int) * 1099511627776 * (94904331171 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082F02LogUp - q11EdgeS005G039082F02LogDown) / q11EdgeS005G039082F02LogDown) = N3.frac (1) (759234649368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2778799677337556722388661009683107230376427531799850396352424648664393106836469658806324091855520820950388936775396480317818808354873377769146810368 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-136678636261918511399125266275860447149164232766995703919093138009584355527912669773052466097775949940621309402177911743219781944 : Int) * 2778799677337556722388661009683107230376427531799850396352424648664393106836469658806324091855520820950388936775396480317818808354873377769146810368 - (1491604033975676824912272543654426595373004610331227213803501587951029645996491797251712815558437024806086483604337043344216944267880709901 : Int) * 369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755) * (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 : Int) = (-1188516597303835026189069173088524560336824672701183239187960489936192887898850523081663497491101342880505343506086096017373497941187999464746907498407 : Int) * 369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755 * 2778799677337556722388661009683107230376427531799850396352424648664393106836469658806324091855520820950388936775396480317818808354873377769146810368 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) / ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2))))) = N3.frac (-1188516597303835026189069173088524560336824672701183239187960489936192887898850523081663497491101342880505343506086096017373497941187999464746907498407) (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G039082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1188516597303835026189069173088524560336824672701183239187960489936192887898850523081663497491101342880505343506086096017373497941187999464746907498407 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040) * (306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000 : Int) = (523136078638367814606959505132711167363110573514431574391037425075641245111270498913881737723377417940894297262012051378465484679310237874053022814469021750522904329 : Int) * 3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) / ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2))))) + ((q11EdgeS005G039082F02LogK : Rat) * L2.lo)) = N3.frac (523136078638367814606959505132711167363110573514431574391037425075641245111270498913881737723377417940894297262012051378465484679310237874053022814469021750522904329) (306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2778799677337556722388661009683107230376427531799850396352424648664393106836469658806324091855520820950388936775396480317818808354873377769146810368 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-136678636261918511399125266275860447149164232766995703919093138009584355527912669773052466097775949940621309402177911743219781944 : Int) * 2778799677337556722388661009683107230376427531799850396352424648664393106836469658806324091855520820950388936775396480317818808354873377769146810368 + (1491604033975676824912272543654426595373004610331227213803501587951029645996491797251712815558437024806086483604337043344216944267880709901 : Int) * 369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755) * (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 : Int) = (-1188516593858229707705255707541174984495099237389542589322825626050104219731972040829767445839644738940515816204026318891354927816046858205942467627097 : Int) * 369091981784531413846701090746579147439229833381766967059772472064563564700790763216323589375029176115023547430895039484043400755 * 2778799677337556722388661009683107230376427531799850396352424648664393106836469658806324091855520820950388936775396480317818808354873377769146810368 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) / ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2))))) = N3.frac (-1188516593858229707705255707541174984495099237389542589322825626050104219731972040829767445839644738940515816204026318891354927816046858205942467627097) (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (759234649368 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1188516593858229707705255707541174984495099237389542589322825626050104219731972040829767445839644738940515816204026318891354927816046858205942467627097 : Int) * 759234649368 + (1 : Int) * 3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040) * (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 : Int) = (-1188516593854002406395974667164758390515781675623870444571353044166864667612723043200692575564036766701264927162800050970059997110466604552376209737817 : Int) * 3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 * 759234649368 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) / ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2))))) + ((q11EdgeS005G039082F02LogUp - q11EdgeS005G039082F02LogDown) / q11EdgeS005G039082F02LogDown)) = N3.frac (-1188516593854002406395974667164758390515781675623870444571353044166864667612723043200692575564036766701264927162800050970059997110466604552376209737817) (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G039082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1188516593854002406395974667164758390515781675623870444571353044166864667612723043200692575564036766701264927162800050970059997110466604552376209737817 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040) * (306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000 : Int) = (523136078967369491147593950972186875739434245568327978768961559059922279762978017614347230357411855458728419855087367301384433663136698113146034664019234253381075191 : Int) * 3209513627324878014358903466183988851084773799228827207787050469207374038396122455921304326093126548197699221975582934767080723649878751323364565975040 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) / ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2))))) + ((q11EdgeS005G039082F02LogUp - q11EdgeS005G039082F02LogDown) / q11EdgeS005G039082F02LogDown)) + ((q11EdgeS005G039082F02LogK : Rat) * L2.hi)) = N3.frac (523136078967369491147593950972186875739434245568327978768961559059922279762978017614347230357411855458728419855087367301384433663136698113146034664019234253381075191) (306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1879209453304 : Int) * 306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000 ≤ (523136078638367814606959505132711167363110573514431574391037425075641245111270498913881737723377417940894297262012051378465484679310237874053022814469021750522904329 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (523136078638367814606959505132711167363110573514431574391037425075641245111270498913881737723377417940894297262012051378465484679310237874053022814469021750522904329 : Int) * 1099511627776 < ((1879209453304 : Int)+1) * 306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) / ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2))))) + ((q11EdgeS005G039082F02LogK : Rat) * L2.lo))) = N3.frac (1879209453304) 1099511627776 := root129_rdn_cert (1879209453304 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1879209454487 : Int)-1) * 306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000 < (523136078967369491147593950972186875739434245568327978768961559059922279762978017614347230357411855458728419855087367301384433663136698113146034664019234253381075191 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (523136078967369491147593950972186875739434245568327978768961559059922279762978017614347230357411855458728419855087367301384433663136698113146034664019234253381075191 : Int) * 1099511627776 ≤ (1879209454487 : Int) * 306083071453559686122789713495634923084714298174746247080521628304231075133907552330141480073273329562921449849661153294284889569270968563400704000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) / ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2))))) + ((q11EdgeS005G039082F02LogUp - q11EdgeS005G039082F02LogDown) / q11EdgeS005G039082F02LogDown)) + ((q11EdgeS005G039082F02LogK : Rat) * L2.hi))) = N3.frac (1879209454487) 1099511627776 := root129_rup_cert (1879209454487 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G039082F02LogPositive.lo = N3.frac (234901181663) (137438953472) := by simp only [q11EdgeS005G039082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G039082F02LogPositive.hi = N3.frac (1879209454487) (1099511627776) := by simp only [q11EdgeS005G039082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1879209453304 : Int) * 137438953472 = (234901181663 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) / ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2))))) + ((q11EdgeS005G039082F02LogK : Rat) * L2.lo))) = q11EdgeS005G039082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1879209454487 : Int) * 1099511627776 = (1879209454487 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G039082F02LogY * q11EdgeS005G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F02LogY) * q11EdgeS005G039082F02LogP6) / ((1 : Rat) - (q11EdgeS005G039082F02LogY ^ 2))))) + ((q11EdgeS005G039082F02LogUp - q11EdgeS005G039082F02LogDown) / q11EdgeS005G039082F02LogDown)) + ((q11EdgeS005G039082F02LogK : Rat) * L2.hi))) = q11EdgeS005G039082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G039082F02LogValue : QI := ⟨((234901181663 : Rat) / 137438953472), ((1879209454487 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082F02LogValue_exact : logI q11EdgeS005G039082F02LogArgument = q11EdgeS005G039082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082F02LogArgument q11EdgeS005G039082F02LogK q11EdgeS005G039082F02LogPositive q11EdgeS005G039082F02LogValue q11EdgeS005G039082F02LogK_exact q11EdgeS005G039082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F02LogArgument = N3.frac (6089900014306069722509507120327658830094832558555801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (6089900014306069722509507120327658830094832558555801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082F02LogPositive.lo = N3.frac (234901181663) (137438953472) := by simp only [q11EdgeS005G039082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082F02LogPositive.hi = N3.frac (1879209454487) (1099511627776) := by simp only [q11EdgeS005G039082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082F02LogValue.lo = N3.frac (234901181663) (137438953472) := by simp only [q11EdgeS005G039082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082F02LogValue.hi = N3.frac (1879209454487) (1099511627776) := by simp only [q11EdgeS005G039082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (234901181663 : Int) * 137438953472 = (234901181663 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082F02LogPositive.lo = q11EdgeS005G039082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1879209454487 : Int) * 1099511627776 = (1879209454487 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082F02LogPositive.hi = q11EdgeS005G039082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082F02AtanMagnitude : Rat := ((78032234088487389822072901 : Rat) / 932983100370150000000000)
def q11EdgeS005G039082F02AtanReduced : Rat := ((932983100370150000000000 : Rat) / 78032234088487389822072901)
def q11EdgeS005G039082F02AtanRatio : Rat := ((932983100370150000000000 : Rat) / 78032234088487389822072901)
def q11EdgeS005G039082F02AtanDown : Rat := ((3286544911 : Rat) / 274877906944)
def q11EdgeS005G039082F02AtanUp : Rat := ((13146179645 : Rat) / 1099511627776)
def q11EdgeS005G039082F02AtanIndex : Nat := 0
theorem q11EdgeS005G039082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082F02AtanArgument = q11EdgeS005G039082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082F02AtanArgument = N3.frac (78032234088487389822072901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 932983100370150000000000 ≤ (78032234088487389822072901 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G039082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G039082F02AtanMagnitude = N3.frac (78032234088487389822072901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (78032234088487389822072901 : Int) * 932983100370150000000000 = (78032234088487389822072901 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G039082F02AtanArgument = q11EdgeS005G039082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G039082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082F02AtanMagnitude = q11EdgeS005G039082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G039082F02AtanMagnitude = N3.frac (78032234088487389822072901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 932983100370150000000000 < (78032234088487389822072901 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (78032234088487389822072901 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (78032234088487389822072901 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 932983100370150000000000 * (78032234088487389822072901 : Int) = (932983100370150000000000 : Int) * 1 * (78032234088487389822072901 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082F02AtanMagnitude) = N3.frac (932983100370150000000000) (78032234088487389822072901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082F02AtanReduced = N3.frac (932983100370150000000000) (78032234088487389822072901) := by simp only [q11EdgeS005G039082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (78032234088487389822072901 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (78032234088487389822072901 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (932983100370150000000000 : Int) * 78032234088487389822072901 = (932983100370150000000000 : Int) * 78032234088487389822072901 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082F02AtanMagnitude) = q11EdgeS005G039082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082F02AtanIndex_exact : atIdx q11EdgeS005G039082F02AtanReduced = q11EdgeS005G039082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G039082F02AtanReduced = N3.frac (932983100370150000000000) (78032234088487389822072901) := by simp only [q11EdgeS005G039082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (78032234088487389822072901 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (932983100370150000000000 : Int) * 8 < (1 : Int) * 78032234088487389822072901 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082F02AtanIndex]
theorem q11EdgeS005G039082F02AtanRatio_exact : (q11EdgeS005G039082F02AtanReduced - (q11EdgeS005G039082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082F02AtanReduced * ((q11EdgeS005G039082F02AtanIndex : Rat) / 4)) = q11EdgeS005G039082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G039082F02AtanReduced = N3.frac (932983100370150000000000) (78032234088487389822072901) := by simp only [q11EdgeS005G039082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (78032234088487389822072901 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78032234088487389822072901 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((932983100370150000000000 : Int) * 1 - (0 : Int) * 78032234088487389822072901) * (78032234088487389822072901 : Int) = (932983100370150000000000 : Int) * 78032234088487389822072901 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082F02AtanReduced - ((q11EdgeS005G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (932983100370150000000000) (78032234088487389822072901) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (78032234088487389822072901 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (932983100370150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 78032234088487389822072901 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F02AtanReduced * ((q11EdgeS005G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082F02AtanReduced * ((q11EdgeS005G039082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (78032234088487389822072901 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (78032234088487389822072901 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (932983100370150000000000 : Int) * 1 * (78032234088487389822072901 : Int) = (932983100370150000000000 : Int) * 78032234088487389822072901 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082F02AtanReduced - ((q11EdgeS005G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082F02AtanReduced * ((q11EdgeS005G039082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (932983100370150000000000) (78032234088487389822072901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082F02AtanRatio = N3.frac (932983100370150000000000) (78032234088487389822072901) := by simp only [q11EdgeS005G039082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (78032234088487389822072901 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (78032234088487389822072901 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (932983100370150000000000 : Int) * 78032234088487389822072901 = (932983100370150000000000 : Int) * 78032234088487389822072901 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082F02AtanReduced - ((q11EdgeS005G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082F02AtanReduced * ((q11EdgeS005G039082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082F02AtanDown_exact : rdn q11EdgeS005G039082F02AtanRatio = q11EdgeS005G039082F02AtanDown := by
  have hBridge1 : q11EdgeS005G039082F02AtanRatio = N3.frac (932983100370150000000000) (78032234088487389822072901) := by simp only [q11EdgeS005G039082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (78032234088487389822072901 : Nat) := by decide +kernel
  have hInt3 : (13146179644 : Int) * 78032234088487389822072901 ≤ (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 < ((13146179644 : Int)+1) * 78032234088487389822072901 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082F02AtanRatio) = N3.frac (13146179644) 1099511627776 := root129_rdn_cert (13146179644 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13146179644 : Int) * 274877906944 = (3286544911 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082F02AtanRatio) = q11EdgeS005G039082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082F02AtanUp_exact : rup q11EdgeS005G039082F02AtanRatio = q11EdgeS005G039082F02AtanUp := by
  have hBridge1 : q11EdgeS005G039082F02AtanRatio = N3.frac (932983100370150000000000) (78032234088487389822072901) := by simp only [q11EdgeS005G039082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (78032234088487389822072901 : Nat) := by decide +kernel
  have hInt3 : ((13146179645 : Int)-1) * 78032234088487389822072901 < (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 ≤ (13146179645 : Int) * 78032234088487389822072901 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082F02AtanRatio) = N3.frac (13146179645) 1099511627776 := root129_rup_cert (13146179645 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082F02AtanUp = N3.frac (13146179645) (1099511627776) := by simp only [q11EdgeS005G039082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13146179645 : Int) * 1099511627776 = (13146179645 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082F02AtanRatio) = q11EdgeS005G039082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082F02AtanH0 : Rat := ((8532590390137738939519426837365674402468941066977025535568032910212065279099193985495226473071115109564746143400091813 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G039082F02AtanH1 : Rat := ((37641196296165888684000791608681647230842545011756913607095756000558243865613326171433147180987 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G039082F02AtanH2 : Rat := ((298901367881594592213776945015888984798052412132809800361359702146524133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G039082F02AtanH3 : Rat := ((565127251728325633560004178942363131383225512575 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G039082F02AtanH4 : Rat := ((831039288587989377629207 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G039082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082F02AtanP1 : Rat := ((10801377452019997921 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G039082F02AtanP2 : Rat := ((116669754861006022489952954500844322241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G039082F02AtanP3 : Rat := ((1260194059488370997899982503704480079693983989121474060961 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G039082F02AtanP4 : Rat := ((13611831699327238414173928110342772620200226120125497207056734949046647262081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G039082F02AtanP5 : Rat := ((147026531997804284911274946164280207665603996189004716068723998366605265860868221874873962133601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G039082F02AtanP6 : Rat := ((1588089067569779941521425086334487291271805089011769813599449495748904721544186882047466419624243854344356744243521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G039082F02AtanH6_exact : hsum (-q11EdgeS005G039082F02AtanDown ^ 2) 6 0 = q11EdgeS005G039082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge8 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (-10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082F02AtanH5_exact : hsum (-q11EdgeS005G039082F02AtanDown ^ 2) 5 1 = q11EdgeS005G039082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge8 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (-10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10801377452019997921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH6)) = q11EdgeS005G039082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F02AtanDown ^ 2) 5 0 q11EdgeS005G039082F02AtanH6 q11EdgeS005G039082F02AtanH5 q11EdgeS005G039082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4109ed14e87fb301 : q11EdgeS005G039082F02AtanH4 = N3.frac (831039288587989377629207) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanH4_exact : hsum (-q11EdgeS005G039082F02AtanDown ^ 2) 4 2 = q11EdgeS005G039082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge8 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (-10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F02AtanH4 = N3.frac (831039288587989377629207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4109ed14e87fb301
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10801377452019997921 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-10801377452019997921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH5) = N3.frac (-10801377452019997921) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-10801377452019997921 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831039288587989377629207 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH5)) = N3.frac (831039288587989377629207) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831039288587989377629207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831039288587989377629207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH5)) = q11EdgeS005G039082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F02AtanDown ^ 2) 4 1 q11EdgeS005G039082F02AtanH5 q11EdgeS005G039082F02AtanH4 q11EdgeS005G039082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_38ad925a5ee4bcb4 : q11EdgeS005G039082F02AtanH3 = N3.frac (565127251728325633560004178942363131383225512575) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanH3_exact : hsum (-q11EdgeS005G039082F02AtanDown ^ 2) 3 3 = q11EdgeS005G039082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge8 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (-10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F02AtanH3 = N3.frac (565127251728325633560004178942363131383225512575) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_38ad925a5ee4bcb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F02AtanH4 = N3.frac (831039288587989377629207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4109ed14e87fb301
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10801377452019997921 : Int) * (831039288587989377629207 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-8976369033497048439580708519563232048878647 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH4) = N3.frac (-8976369033497048439580708519563232048878647) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-8976369033497048439580708519563232048878647 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565127251728325633560004178942363131383225512575 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH4)) = N3.frac (565127251728325633560004178942363131383225512575) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565127251728325633560004178942363131383225512575 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565127251728325633560004178942363131383225512575 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH4)) = q11EdgeS005G039082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F02AtanDown ^ 2) 3 2 q11EdgeS005G039082F02AtanH4 q11EdgeS005G039082F02AtanH3 q11EdgeS005G039082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_04f95b15810d6052 : q11EdgeS005G039082F02AtanH2 = N3.frac (298901367881594592213776945015888984798052412132809800361359702146524133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanH2_exact : hsum (-q11EdgeS005G039082F02AtanDown ^ 2) 2 4 = q11EdgeS005G039082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge8 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (-10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F02AtanH2 = N3.frac (298901367881594592213776945015888984798052412132809800361359702146524133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_04f95b15810d6052
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F02AtanH3 = N3.frac (565127251728325633560004178942363131383225512575) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_38ad925a5ee4bcb4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10801377452019997921 : Int) * (565127251728325633560004178942363131383225512575 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-6104152754340365898183653796936022247249044864013461823425659356575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH3) = N3.frac (-6104152754340365898183653796936022247249044864013461823425659356575) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-6104152754340365898183653796936022247249044864013461823425659356575 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298901367881594592213776945015888984798052412132809800361359702146524133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH3)) = N3.frac (298901367881594592213776945015888984798052412132809800361359702146524133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298901367881594592213776945015888984798052412132809800361359702146524133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298901367881594592213776945015888984798052412132809800361359702146524133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH3)) = q11EdgeS005G039082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F02AtanDown ^ 2) 2 3 q11EdgeS005G039082F02AtanH3 q11EdgeS005G039082F02AtanH2 q11EdgeS005G039082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3058a85ab0feb47 : q11EdgeS005G039082F02AtanH1 = N3.frac (37641196296165888684000791608681647230842545011756913607095756000558243865613326171433147180987) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanH1_exact : hsum (-q11EdgeS005G039082F02AtanDown ^ 2) 1 5 = q11EdgeS005G039082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge8 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (-10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F02AtanH1 = N3.frac (37641196296165888684000791608681647230842545011756913607095756000558243865613326171433147180987) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b3058a85ab0feb47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F02AtanH2 = N3.frac (298901367881594592213776945015888984798052412132809800361359702146524133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_04f95b15810d6052
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10801377452019997921 : Int) * (298901367881594592213776945015888984798052412132809800361359702146524133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-3228546495414190240084713123661185388590903189588304660119503510722554013136158836036327493 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH2) = N3.frac (-3228546495414190240084713123661185388590903189588304660119503510722554013136158836036327493) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-3228546495414190240084713123661185388590903189588304660119503510722554013136158836036327493 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37641196296165888684000791608681647230842545011756913607095756000558243865613326171433147180987 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH2)) = N3.frac (37641196296165888684000791608681647230842545011756913607095756000558243865613326171433147180987) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37641196296165888684000791608681647230842545011756913607095756000558243865613326171433147180987 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37641196296165888684000791608681647230842545011756913607095756000558243865613326171433147180987 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH2)) = q11EdgeS005G039082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F02AtanDown ^ 2) 1 4 q11EdgeS005G039082F02AtanH2 q11EdgeS005G039082F02AtanH1 q11EdgeS005G039082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b1a541068c757352 : q11EdgeS005G039082F02AtanH0 = N3.frac (8532590390137738939519426837365674402468941066977025535568032910212065279099193985495226473071115109564746143400091813) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanH0_exact : hsum (-q11EdgeS005G039082F02AtanDown ^ 2) 0 6 = q11EdgeS005G039082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge8 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (-10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F02AtanH0 = N3.frac (8532590390137738939519426837365674402468941066977025535568032910212065279099193985495226473071115109564746143400091813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b1a541068c757352
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F02AtanH1 = N3.frac (37641196296165888684000791608681647230842545011756913607095756000558243865613326171433147180987) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b3058a85ab0feb47
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10801377452019997921 : Int) * (37641196296165888684000791608681647230842545011756913607095756000558243865613326171433147180987 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-406576768940464889752784321676962193639968783147758459519380144898842040670687539175562752399433897439230750728027 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH1) = N3.frac (-406576768940464889752784321676962193639968783147758459519380144898842040670687539175562752399433897439230750728027) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-406576768940464889752784321676962193639968783147758459519380144898842040670687539175562752399433897439230750728027 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532590390137738939519426837365674402468941066977025535568032910212065279099193985495226473071115109564746143400091813 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH1)) = N3.frac (8532590390137738939519426837365674402468941066977025535568032910212065279099193985495226473071115109564746143400091813) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532590390137738939519426837365674402468941066977025535568032910212065279099193985495226473071115109564746143400091813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532590390137738939519426837365674402468941066977025535568032910212065279099193985495226473071115109564746143400091813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082F02AtanDown ^ 2)) * q11EdgeS005G039082F02AtanH1)) = q11EdgeS005G039082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F02AtanDown ^ 2) 0 5 q11EdgeS005G039082F02AtanH1 q11EdgeS005G039082F02AtanH0 q11EdgeS005G039082F02AtanH1_exact hBridge33
theorem q11EdgeS005G039082F02AtanP0_exact : (q11EdgeS005G039082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G039082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a97c9fcaff51ac6 : q11EdgeS005G039082F02AtanP1 = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanP1_exact : (q11EdgeS005G039082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G039082F02AtanP1 = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3a97c9fcaff51ac6
  have hBridge2 : q11EdgeS005G039082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge10 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10801377452019997921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F02AtanP0 * (q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10801377452019997921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (10801377452019997921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F02AtanP0 * (q11EdgeS005G039082F02AtanDown ^ 2)) = q11EdgeS005G039082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02AtanDown ^ 2) 0 q11EdgeS005G039082F02AtanP0 q11EdgeS005G039082F02AtanP1 q11EdgeS005G039082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_00e6706701061f83 : q11EdgeS005G039082F02AtanP2 = N3.frac (116669754861006022489952954500844322241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanP2_exact : (q11EdgeS005G039082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G039082F02AtanP2 = N3.frac (116669754861006022489952954500844322241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_00e6706701061f83
  have hBridge2 : q11EdgeS005G039082F02AtanP1 = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3a97c9fcaff51ac6
  have hBridge3 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge10 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10801377452019997921 : Int) * (10801377452019997921 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (116669754861006022489952954500844322241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F02AtanP1 * (q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (116669754861006022489952954500844322241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116669754861006022489952954500844322241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (116669754861006022489952954500844322241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F02AtanP1 * (q11EdgeS005G039082F02AtanDown ^ 2)) = q11EdgeS005G039082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02AtanDown ^ 2) 1 q11EdgeS005G039082F02AtanP1 q11EdgeS005G039082F02AtanP2 q11EdgeS005G039082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a60dd5a81f6d77ea : q11EdgeS005G039082F02AtanP3 = N3.frac (1260194059488370997899982503704480079693983989121474060961) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanP3_exact : (q11EdgeS005G039082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G039082F02AtanP3 = N3.frac (1260194059488370997899982503704480079693983989121474060961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a60dd5a81f6d77ea
  have hBridge2 : q11EdgeS005G039082F02AtanP2 = N3.frac (116669754861006022489952954500844322241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_00e6706701061f83
  have hBridge3 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge10 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116669754861006022489952954500844322241 : Int) * (10801377452019997921 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1260194059488370997899982503704480079693983989121474060961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F02AtanP2 * (q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (1260194059488370997899982503704480079693983989121474060961) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1260194059488370997899982503704480079693983989121474060961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1260194059488370997899982503704480079693983989121474060961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F02AtanP2 * (q11EdgeS005G039082F02AtanDown ^ 2)) = q11EdgeS005G039082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02AtanDown ^ 2) 2 q11EdgeS005G039082F02AtanP2 q11EdgeS005G039082F02AtanP3 q11EdgeS005G039082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dca3de7459cadb5b : q11EdgeS005G039082F02AtanP4 = N3.frac (13611831699327238414173928110342772620200226120125497207056734949046647262081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanP4_exact : (q11EdgeS005G039082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G039082F02AtanP4 = N3.frac (13611831699327238414173928110342772620200226120125497207056734949046647262081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dca3de7459cadb5b
  have hBridge2 : q11EdgeS005G039082F02AtanP3 = N3.frac (1260194059488370997899982503704480079693983989121474060961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a60dd5a81f6d77ea
  have hBridge3 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge10 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1260194059488370997899982503704480079693983989121474060961 : Int) * (10801377452019997921 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (13611831699327238414173928110342772620200226120125497207056734949046647262081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F02AtanP3 * (q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (13611831699327238414173928110342772620200226120125497207056734949046647262081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13611831699327238414173928110342772620200226120125497207056734949046647262081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (13611831699327238414173928110342772620200226120125497207056734949046647262081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F02AtanP3 * (q11EdgeS005G039082F02AtanDown ^ 2)) = q11EdgeS005G039082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02AtanDown ^ 2) 3 q11EdgeS005G039082F02AtanP3 q11EdgeS005G039082F02AtanP4 q11EdgeS005G039082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1acbf9406f12cbe8 : q11EdgeS005G039082F02AtanP5 = N3.frac (147026531997804284911274946164280207665603996189004716068723998366605265860868221874873962133601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanP5_exact : (q11EdgeS005G039082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G039082F02AtanP5 = N3.frac (147026531997804284911274946164280207665603996189004716068723998366605265860868221874873962133601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1acbf9406f12cbe8
  have hBridge2 : q11EdgeS005G039082F02AtanP4 = N3.frac (13611831699327238414173928110342772620200226120125497207056734949046647262081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dca3de7459cadb5b
  have hBridge3 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge10 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13611831699327238414173928110342772620200226120125497207056734949046647262081 : Int) * (10801377452019997921 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (147026531997804284911274946164280207665603996189004716068723998366605265860868221874873962133601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F02AtanP4 * (q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (147026531997804284911274946164280207665603996189004716068723998366605265860868221874873962133601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147026531997804284911274946164280207665603996189004716068723998366605265860868221874873962133601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (147026531997804284911274946164280207665603996189004716068723998366605265860868221874873962133601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F02AtanP4 * (q11EdgeS005G039082F02AtanDown ^ 2)) = q11EdgeS005G039082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02AtanDown ^ 2) 4 q11EdgeS005G039082F02AtanP4 q11EdgeS005G039082F02AtanP5 q11EdgeS005G039082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b302708d5106ef7a : q11EdgeS005G039082F02AtanP6 = N3.frac (1588089067569779941521425086334487291271805089011769813599449495748904721544186882047466419624243854344356744243521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanP6_exact : (q11EdgeS005G039082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G039082F02AtanP6 = N3.frac (1588089067569779941521425086334487291271805089011769813599449495748904721544186882047466419624243854344356744243521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b302708d5106ef7a
  have hBridge2 : q11EdgeS005G039082F02AtanP5 = N3.frac (147026531997804284911274946164280207665603996189004716068723998366605265860868221874873962133601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1acbf9406f12cbe8
  have hBridge3 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3286544911 : Int) * (3286544911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10801377452019997921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F02AtanDown ^ 2) = (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanDown) := pow_two q11EdgeS005G039082F02AtanDown
  have hBridge10 : (q11EdgeS005G039082F02AtanDown ^ 2) = N3.frac (10801377452019997921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147026531997804284911274946164280207665603996189004716068723998366605265860868221874873962133601 : Int) * (10801377452019997921 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1588089067569779941521425086334487291271805089011769813599449495748904721544186882047466419624243854344356744243521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F02AtanP5 * (q11EdgeS005G039082F02AtanDown ^ 2)) = N3.frac (1588089067569779941521425086334487291271805089011769813599449495748904721544186882047466419624243854344356744243521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1588089067569779941521425086334487291271805089011769813599449495748904721544186882047466419624243854344356744243521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1588089067569779941521425086334487291271805089011769813599449495748904721544186882047466419624243854344356744243521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F02AtanP5 * (q11EdgeS005G039082F02AtanDown ^ 2)) = q11EdgeS005G039082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F02AtanDown ^ 2) 5 q11EdgeS005G039082F02AtanP5 q11EdgeS005G039082F02AtanP6 q11EdgeS005G039082F02AtanP5_exact hBridge19
def q11EdgeS005G039082F02AtanSeries : QI := ⟨((2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493 : Rat) / (3465 * 2 ^ 494)), ((2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS005G039082F02AtanShifted : QI := ⟨((2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493 : Rat) / (3465 * 2 ^ 494)), ((2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS005G039082F02AtanPositive : QI := ⟨((5269299261428510605112632076234087302649608677767257109982857121273074277038011061694959824577180523975473427202902216698706734838406746713075650837569700420701714601 : Rat) / (66089630126953125 * 2 ^ 494)), ((5269299261431584941286374630579287287980109950623099646144528123316242128528681658660914474947351230911747812342980090227344404083215824254018882579920619796910770007 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS005G039082F02AtanValue : QI := ⟨((1713963272917 : Rat) / 1099511627776), ((1713963272919 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_23b416d291768f6a : q11EdgeS005G039082F02AtanSeries.lo = N3.frac (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29f3a9d3f22ef85e : q11EdgeS005G039082F02AtanSeries.hi = N3.frac (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanSeries_exact : atser q11EdgeS005G039082F02AtanRatio = q11EdgeS005G039082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082F02AtanRatio q11EdgeS005G039082F02AtanDown q11EdgeS005G039082F02AtanUp q11EdgeS005G039082F02AtanH0 q11EdgeS005G039082F02AtanP6 q11EdgeS005G039082F02AtanSeries
    q11EdgeS005G039082F02AtanDown_exact q11EdgeS005G039082F02AtanUp_exact q11EdgeS005G039082F02AtanH0_exact q11EdgeS005G039082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F02AtanDown = N3.frac (3286544911) (274877906944) := by simp only [q11EdgeS005G039082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082F02AtanUp = N3.frac (13146179645) (1099511627776) := by simp only [q11EdgeS005G039082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082F02AtanH0 = N3.frac (8532590390137738939519426837365674402468941066977025535568032910212065279099193985495226473071115109564746143400091813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b1a541068c757352
  have hBridge7 : q11EdgeS005G039082F02AtanP6 = N3.frac (1588089067569779941521425086334487291271805089011769813599449495748904721544186882047466419624243854344356744243521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b302708d5106ef7a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (3286544911 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3286544911 : Int) * (8532590390137738939519426837365674402468941066977025535568032910212065279099193985495226473071115109564746143400091813 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (28042741524354690500724109057980981853517264099232253427838168055337983073823250657231144379864351904435223862598447984947913643 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanH0) = N3.frac (28042741524354690500724109057980981853517264099232253427838168055337983073823250657231144379864351904435223862598447984947913643) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3286544911 : Int) * (1588089067569779941521425086334487291271805089011769813599449495748904721544186882047466419624243854344356744243521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5219326043236195404197117214960344850923525733075534099988689332655078946414919458826058021859449171718470899362072487271631 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanP6) = N3.frac (5219326043236195404197117214960344850923525733075534099988689332655078946414919458826058021859449171718470899362072487271631) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5219326043236195404197117214960344850923525733075534099988689332655078946414919458826058021859449171718470899362072487271631 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (401486618710476569553624401150795757763348133313502623076053025588852226647301496832773693989188397824497761489390191328587 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanP6) / (13 : Rat)) = N3.frac (401486618710476569553624401150795757763348133313502623076053025588852226647301496832773693989188397824497761489390191328587) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((28042741524354690500724109057980981853517264099232253427838168055337983073823250657231144379864351904435223862598447984947913643 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (401486618710476569553624401150795757763348133313502623076053025588852226647301496832773693989188397824497761489390191328587 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanH0) - ((q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanP6) / (13 : Rat))) = N3.frac (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((28042741524354690500724109057980981853517264099232253427838168055337983073823250657231144379864351904435223862598447984947913643 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (401486618710476569553624401150795757763348133313502623076053025588852226647301496832773693989188397824497761489390191328587 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (2118849642598230608730760702410720109608789375450345744751375410426868565256121943159469327893209207172511037886075256786078361776610486776950375226403 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanH0) + ((q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanP6) / (13 : Rat))) = N3.frac (2118849642598230608730760702410720109608789375450345744751375410426868565256121943159469327893209207172511037886075256786078361776610486776950375226403) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((13146179645 : Int) * 274877906944 - (3286544911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082F02AtanUp - q11EdgeS005G039082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((2118849642598230608730760702410720109608789375450345744751375410426868565256121943159469327893209207172511037886075256786078361776610486776950375226403 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanH0) + ((q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G039082F02AtanUp - q11EdgeS005G039082F02AtanDown)) = N3.frac (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082F02AtanSeries.lo = N3.frac (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23b416d291768f6a
  have hBridge52 : q11EdgeS005G039082F02AtanSeries.hi = N3.frac (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_29f3a9d3f22ef85e
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanH0) - ((q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanP6) / (13 : Rat))) = q11EdgeS005G039082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanH0) + ((q11EdgeS005G039082F02AtanDown * q11EdgeS005G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G039082F02AtanUp - q11EdgeS005G039082F02AtanDown)) = q11EdgeS005G039082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c85c29f1c7c6495b : q11EdgeS005G039082F02AtanShifted.lo = N3.frac (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b5b6a411f56f8fe : q11EdgeS005G039082F02AtanShifted.hi = N3.frac (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanShifted_exact : atanS q11EdgeS005G039082F02AtanReduced = q11EdgeS005G039082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082F02AtanReduced q11EdgeS005G039082F02AtanRatio q11EdgeS005G039082F02AtanIndex q11EdgeS005G039082F02AtanSeries q11EdgeS005G039082F02AtanShifted
    q11EdgeS005G039082F02AtanIndex_exact q11EdgeS005G039082F02AtanRatio_exact q11EdgeS005G039082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F02AtanSeries.lo = N3.frac (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23b416d291768f6a
  have hBridge5 : q11EdgeS005G039082F02AtanSeries.hi = N3.frac (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_29f3a9d3f22ef85e
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082F02AtanSeries.lo) = N3.frac (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082F02AtanSeries.hi) = N3.frac (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082F02AtanShifted.lo = N3.frac (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c85c29f1c7c6495b
  have hBridge17 : q11EdgeS005G039082F02AtanShifted.hi = N3.frac (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b5b6a411f56f8fe
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082F02AtanSeries.lo) = q11EdgeS005G039082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082F02AtanSeries.hi) = q11EdgeS005G039082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bfa055e47d94d3ab : q11EdgeS005G039082F02AtanPositive.lo = N3.frac (5269299261428510605112632076234087302649608677767257109982857121273074277038011061694959824577180523975473427202902216698706734838406746713075650837569700420701714601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f6409c4c33ba4f6 : q11EdgeS005G039082F02AtanPositive.hi = N3.frac (5269299261431584941286374630579287287980109950623099646144528123316242128528681658660914474947351230911747812342980090227344404083215824254018882579920619796910770007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F02AtanPositive_exact : atanP q11EdgeS005G039082F02AtanMagnitude = q11EdgeS005G039082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082F02AtanMagnitude q11EdgeS005G039082F02AtanReduced q11EdgeS005G039082F02AtanShifted q11EdgeS005G039082F02AtanPositive
    q11EdgeS005G039082F02AtanReduced_exact q11EdgeS005G039082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F02AtanMagnitude = N3.frac (78032234088487389822072901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 932983100370150000000000 < (78032234088487389822072901 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082F02AtanShifted.lo = N3.frac (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c85c29f1c7c6495b
  have hBridge24 : q11EdgeS005G039082F02AtanShifted.hi = N3.frac (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b5b6a411f56f8fe
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (2118849642759414364230554486458938157246033260988609252897395063474891831826420511691496451370025334578795246184829953577483949395151120034111961340963 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5269299261428510605112632076234087302649608677767257109982857121273074277038011061694959824577180523975473427202902216698706734838406746713075650837569700420701714601 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082F02AtanShifted.hi) = N3.frac (5269299261428510605112632076234087302649608677767257109982857121273074277038011061694959824577180523975473427202902216698706734838406746713075650837569700420701714601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (2118849642598230608730757920108452446006162368833245769736774110424304702682944026112001997147278541373137986764375911710481438007123365302924468118493 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5269299261431584941286374630579287287980109950623099646144528123316242128528681658660914474947351230911747812342980090227344404083215824254018882579920619796910770007 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082F02AtanShifted.lo) = N3.frac (5269299261431584941286374630579287287980109950623099646144528123316242128528681658660914474947351230911747812342980090227344404083215824254018882579920619796910770007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082F02AtanPositive.lo = N3.frac (5269299261428510605112632076234087302649608677767257109982857121273074277038011061694959824577180523975473427202902216698706734838406746713075650837569700420701714601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bfa055e47d94d3ab
  have hBridge46 : q11EdgeS005G039082F02AtanPositive.hi = N3.frac (5269299261431584941286374630579287287980109950623099646144528123316242128528681658660914474947351230911747812342980090227344404083215824254018882579920619796910770007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f6409c4c33ba4f6
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5269299261428510605112632076234087302649608677767257109982857121273074277038011061694959824577180523975473427202902216698706734838406746713075650837569700420701714601 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5269299261428510605112632076234087302649608677767257109982857121273074277038011061694959824577180523975473427202902216698706734838406746713075650837569700420701714601 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082F02AtanShifted.hi) = q11EdgeS005G039082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5269299261431584941286374630579287287980109950623099646144528123316242128528681658660914474947351230911747812342980090227344404083215824254018882579920619796910770007 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5269299261431584941286374630579287287980109950623099646144528123316242128528681658660914474947351230911747812342980090227344404083215824254018882579920619796910770007 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082F02AtanShifted.lo) = q11EdgeS005G039082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082F02AtanValue_exact : atanI q11EdgeS005G039082F02AtanArgument = q11EdgeS005G039082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082F02AtanArgument q11EdgeS005G039082F02AtanMagnitude q11EdgeS005G039082F02AtanPositive q11EdgeS005G039082F02AtanValue
    q11EdgeS005G039082F02AtanMagnitude_exact q11EdgeS005G039082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F02AtanArgument = N3.frac (78032234088487389822072901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 932983100370150000000000 ≤ (78032234088487389822072901 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G039082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082F02AtanPositive.lo = N3.frac (5269299261428510605112632076234087302649608677767257109982857121273074277038011061694959824577180523975473427202902216698706734838406746713075650837569700420701714601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bfa055e47d94d3ab
  have hBridge10 : q11EdgeS005G039082F02AtanPositive.hi = N3.frac (5269299261431584941286374630579287287980109950623099646144528123316242128528681658660914474947351230911747812342980090227344404083215824254018882579920619796910770007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f6409c4c33ba4f6
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1713963272917 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5269299261428510605112632076234087302649608677767257109982857121273074277038011061694959824577180523975473427202902216698706734838406746713075650837569700420701714601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2160980655562899921848082275186650092631947392570443522265971119876822227003408140896848443962107042716248385837128396778438669260329325926899975022414229099696357376 rfl
  have hInt13 : (5269299261428510605112632076234087302649608677767257109982857121273074277038011061694959824577180523975473427202902216698706734838406746713075650837569700420701714601 : Int) * 1099511627776 < ((1713963272917 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1219287696576135416194803475198762797811456533783970552023709775467525608937369319639670508261330357305251713017769712075538591904900020506317356177585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS005G039082F02AtanPositive.lo) = N3.frac (1713963272917) 1099511627776 := root129_rdn_cert (1713963272917 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1713963272919 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5269299261431584941286374630579287287980109950623099646144528123316242128528681658660914474947351230911747812342980090227344404083215824254018882579920619796910770007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2160980674146180061856174207792013061955894593275056004636796436632330538921075162663684430234372749035316785855294950995182893478595998935934644168171266622128914431 rfl
  have hInt17 : (5269299261431584941286374630579287287980109950623099646144528123316242128528681658660914474947351230911747812342980090227344404083215824254018882579920619796910770007 : Int) * 1099511627776 ≤ (1713963272919 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1219287677992855276186711542593399828487509333079358069652884458712017297019702297872834521989064650986183312999603157858794367686633347497282687031828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS005G039082F02AtanPositive.hi) = N3.frac (1713963272919) 1099511627776 := root129_rup_cert (1713963272919 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G039082F02AtanValue.lo = N3.frac (1713963272917) (1099511627776) := by simp only [q11EdgeS005G039082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G039082F02AtanValue.hi = N3.frac (1713963272919) (1099511627776) := by simp only [q11EdgeS005G039082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1713963272917 : Int) * 1099511627776 = (1713963272917 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G039082F02AtanPositive.lo) = q11EdgeS005G039082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1713963272919 : Int) * 1099511627776 = (1713963272919 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G039082F02AtanPositive.hi) = q11EdgeS005G039082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G039082F02 : EV := ⟨⟨((-81912233809 : Rat) / 274877906944), ((-327648933845 : Rat) / 1099511627776)⟩, ⟨((234901181663 : Rat) / 274877906944), ((1879209454487 : Rat) / 2199023255552)⟩, ⟨((1713963272917 : Rat) / 1099511627776), ((1713963272919 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G039082F02AtU_exact : edge q11EdgeS005G039082F02U q11EdgeS005G039082Y = q11EdgeS005G039082F02 := by
  refine q11Edge082_exact q11EdgeS005G039082F02U q11EdgeS005G039082Y q11EdgeS005G039082F02LogArgument q11EdgeS005G039082F02AtanArgument q11EdgeS005G039082F02LogValue q11EdgeS005G039082F02AtanValue q11EdgeS005G039082F02
    q11EdgeS005G039082F02LogArgument_exact q11EdgeS005G039082F02AtanArgument_exact q11EdgeS005G039082F02LogValue_exact q11EdgeS005G039082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F02U = N3.frac (78032234088487389822072901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 33202592173158307014245000 ≤ (78032234088487389822072901 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G039082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082F02LogValue.lo = N3.frac (234901181663) (137438953472) := by simp only [q11EdgeS005G039082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082F02LogValue.hi = N3.frac (1879209454487) (1099511627776) := by simp only [q11EdgeS005G039082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (234901181663 : Int) * (274877906944 : Int) = (234901181663 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.lo) = N3.frac (234901181663) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1879209454487 : Int) * (2199023255552 : Int) = (1879209454487 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.hi) = N3.frac (1879209454487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082F02AtanValue.lo = N3.frac (1713963272917) (1099511627776) := by simp only [q11EdgeS005G039082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082F02AtanValue.hi = N3.frac (1713963272919) (1099511627776) := by simp only [q11EdgeS005G039082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((234901181663 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-39976725281 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.lo) - (1 : Rat)) = N3.frac (-39976725281) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (78032234088487389822072901 : Int) * (-39976725281 : Int) * (9126659041672991850042219592417280000 : Int) = (-3119473185218143827749763833231710181 : Int) * 33202592173158307014245000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.lo) - (1 : Rat))) = N3.frac (-3119473185218143827749763833231710181) (9126659041672991850042219592417280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (1713963272917 : Int) * (57041619010456199062763872452608 : Int) = (2498591825447925325265980546875 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082F02AtanValue.lo) = N3.frac (2498591825447925325265980546875) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-3119473185218143827749763833231710181 : Int) * 57041619010456199062763872452608 + (2498591825447925325265980546875 : Int) * 9126659041672991850042219592417280000) * (9126659041672991850042219592417280000 : Int) = (-2719698493146475775707206945731710181 : Int) * 9126659041672991850042219592417280000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F02AtanValue.lo)) = N3.frac (-2719698493146475775707206945731710181) (9126659041672991850042219592417280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1879209454487 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-319813801065 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.hi) - (1 : Rat)) = N3.frac (-319813801065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (78032234088487389822072901 : Int) * (-319813801065 : Int) * (14602654466676786960067551347867648000 : Int) = (-4991157077886603539063505701268287913 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.hi) - (1 : Rat))) = N3.frac (-4991157077886603539063505701268287913) (14602654466676786960067551347867648000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (1713963272919 : Int) * (57041619010456199062763872452608 : Int) = (2498591825450840897454637265625 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082F02AtanValue.hi) = N3.frac (2498591825450840897454637265625) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-4991157077886603539063505701268287913 : Int) * 57041619010456199062763872452608 + (2498591825450840897454637265625 : Int) * 14602654466676786960067551347867648000) * (14602654466676786960067551347867648000 : Int) = (-4351517570571188269315118561268287913 : Int) * 14602654466676786960067551347867648000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F02AtanValue.hi)) = N3.frac (-4351517570571188269315118561268287913) (14602654466676786960067551347867648000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9126659041672991850042219592417280000 : Nat) := by decide +kernel
  have hInt79 : (-327648935236 : Int) * 9126659041672991850042219592417280000 ≤ (-2719698493146475775707206945731710181 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2719698493146475775707206945731710181 : Int) * 1099511627776 < ((-327648935236 : Int)+1) * 9126659041672991850042219592417280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F02AtanValue.lo))) = N3.frac (-327648935236) 1099511627776 := root129_rdn_cert (-327648935236 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14602654466676786960067551347867648000 : Nat) := by decide +kernel
  have hInt83 : ((-327648933845 : Int)-1) * 14602654466676786960067551347867648000 < (-4351517570571188269315118561268287913 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-4351517570571188269315118561268287913 : Int) * 1099511627776 ≤ (-327648933845 : Int) * 14602654466676786960067551347867648000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F02AtanValue.hi))) = N3.frac (-327648933845) 1099511627776 := root129_rup_cert (-327648933845 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082F02.g.lo = N3.frac (-81912233809) (274877906944) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-327648935236 : Int) * 274877906944 = (-81912233809 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F02AtanValue.lo))) = q11EdgeS005G039082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082F02.g.hi = N3.frac (-327648933845) (1099511627776) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-327648933845 : Int) * 1099511627776 = (-327648933845 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F02AtanValue.hi))) = q11EdgeS005G039082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082F02.l.lo = N3.frac (234901181663) (274877906944) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (234901181663 : Int) * 274877906944 = (234901181663 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.lo) = q11EdgeS005G039082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082F02.l.hi = N3.frac (1879209454487) (2199023255552) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1879209454487 : Int) * 2199023255552 = (1879209454487 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F02LogValue.hi) = q11EdgeS005G039082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082F02.a.lo = N3.frac (1713963272917) (1099511627776) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1713963272917 : Int) * 1099511627776 = (1713963272917 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082F02AtanValue.lo = q11EdgeS005G039082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082F02.a.hi = N3.frac (1713963272919) (1099511627776) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1713963272919 : Int) * 1099511627776 = (1713963272919 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082F02AtanValue.hi = q11EdgeS005G039082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082F02_exact : edge (q11EdgeS005G039082X + frequencyEdge 2) q11EdgeS005G039082Y = q11EdgeS005G039082F02 := by
  rw [q11EdgeS005G039082F02U_exact]
  exact q11EdgeS005G039082F02AtU_exact

end Li2Lean.P0.Q11Data
end
