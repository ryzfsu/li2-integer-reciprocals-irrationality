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

def q11EdgeS005G039082F00U : Rat := ((11627049742170775793582901 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082F00LogArgument : Rat := ((136058743172489801246532004049496953610370759575801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082F00AtanArgument : Rat := ((3875683247390258597860967 : Rat) / 310994366790050000000000)
theorem q11EdgeS005G039082F00U_exact : q11EdgeS005G039082X + frequencyEdge 0 = q11EdgeS005G039082F00U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 2 + (1 : Int) * 33202592173158307014245000) * (33202592173158307014245000 : Int) = (11627049742170775793582901 : Int) * 33202592173158307014245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X + frequencyEdge 0) = N3.frac (11627049742170775793582901) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082F00U = N3.frac (11627049742170775793582901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11627049742170775793582901 : Int) * 33202592173158307014245000 = (11627049742170775793582901 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X + frequencyEdge 0) = q11EdgeS005G039082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082F00LogArgument_exact : q11EdgeS005G039082F00U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082F00LogArgument := by
  have hBridge1 : q11EdgeS005G039082F00U = N3.frac (11627049742170775793582901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11627049742170775793582901 : Int) * (11627049742170775793582901 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (135188285706913503857464993026996953610370759575801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F00U * q11EdgeS005G039082F00U) = N3.frac (135188285706913503857464993026996953610370759575801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00U ^ 2) = (q11EdgeS005G039082F00U * q11EdgeS005G039082F00U) := pow_two q11EdgeS005G039082F00U
  have hBridge8 : (q11EdgeS005G039082F00U ^ 2) = N3.frac (135188285706913503857464993026996953610370759575801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((135188285706913503857464993026996953610370759575801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (136058743172489801246532004049496953610370759575801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082F00U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (136058743172489801246532004049496953610370759575801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082F00LogArgument = N3.frac (136058743172489801246532004049496953610370759575801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (136058743172489801246532004049496953610370759575801 : Int) * 1102412127017073268393229134119529166632920025000000 = (136058743172489801246532004049496953610370759575801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082F00U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082F00AtanArgument_exact : q11EdgeS005G039082F00U / q11EdgeS005G039082Y = q11EdgeS005G039082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G039082F00U = N3.frac (11627049742170775793582901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11627049742170775793582901 : Int) * 6640518434631661402849 * (310994366790050000000000 : Int) = (3875683247390258597860967 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F00U / q11EdgeS005G039082Y) = N3.frac (3875683247390258597860967) (310994366790050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082F00AtanArgument = N3.frac (3875683247390258597860967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3875683247390258597860967 : Int) * 310994366790050000000000 = (3875683247390258597860967 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082F00U / q11EdgeS005G039082Y) = q11EdgeS005G039082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082F00LogK : Int := -3
def q11EdgeS005G039082F00LogDown : Rat := ((67850383043 : Rat) / 68719476736)
def q11EdgeS005G039082F00LogUp : Rat := ((1085606128689 : Rat) / 1099511627776)
def q11EdgeS005G039082F00LogY : Rat := ((-869093693 : Rat) / 136569859779)
theorem q11EdgeS005G039082F00LogK_exact : logRed q11EdgeS005G039082F00LogArgument = q11EdgeS005G039082F00LogK := by
  have hBridge1 : q11EdgeS005G039082F00LogArgument = N3.frac (136058743172489801246532004049496953610370759575801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (272957872236450723543389398258828781547261574064201 : Int) * 136058743172489801246532004049496953610370759575801 + (-33688222512589763349770788604621101368566883874652 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082F00LogArgument.num = (136058743172489801246532004049496953610370759575801 : Int) ∧ q11EdgeS005G039082F00LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (272957872236450723543389398258828781547261574064201) (-33688222512589763349770788604621101368566883874652) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 166 ≤ 136058743172489801246532004049496953610370759575801 := by decide +kernel
  have hInt6 : (136058743172489801246532004049496953610370759575801 : Nat) < 2 ^ (166 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 136058743172489801246532004049496953610370759575801 = 166 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 169 ≤ 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hInt9 : (1102412127017073268393229134119529166632920025000000 : Nat) < 2 ^ (169 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1102412127017073268393229134119529166632920025000000 = 169 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (137801515877134158549153641764941145829115003125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (136058743172489801246532004049496953610370759575801 : Int) * 8 * (137801515877134158549153641764941145829115003125000 : Int) = (136058743172489801246532004049496953610370759575801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082F00LogArgument / pow2z (-3 : Int)) = N3.frac (136058743172489801246532004049496953610370759575801) (137801515877134158549153641764941145829115003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (137801515877134158549153641764941145829115003125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (136058743172489801246532004049496953610370759575801 : Int) * 3 ≤ (4 : Int) * 137801515877134158549153641764941145829115003125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082F00LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (137801515877134158549153641764941145829115003125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 137801515877134158549153641764941145829115003125000 ≤ (136058743172489801246532004049496953610370759575801 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082F00LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (166 : Int) - 169 = -3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082F00LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 136058743172489801246532004049496953610370759575801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G039082F00LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS005G039082F00LogDown_exact : rdn (q11EdgeS005G039082F00LogArgument / pow2z q11EdgeS005G039082F00LogK) = q11EdgeS005G039082F00LogDown := by
  have hInt1 : (-3 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G039082F00LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G039082F00LogK]
  have hBridge9 : pow2z q11EdgeS005G039082F00LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G039082F00LogArgument = N3.frac (136058743172489801246532004049496953610370759575801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (137801515877134158549153641764941145829115003125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (136058743172489801246532004049496953610370759575801 : Int) * 8 * (137801515877134158549153641764941145829115003125000 : Int) = (136058743172489801246532004049496953610370759575801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082F00LogArgument / pow2z q11EdgeS005G039082F00LogK) = N3.frac (136058743172489801246532004049496953610370759575801) (137801515877134158549153641764941145829115003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (137801515877134158549153641764941145829115003125000 : Nat) := by decide +kernel
  have hInt18 : (1085606128688 : Int) * 137801515877134158549153641764941145829115003125000 ≤ (136058743172489801246532004049496953610370759575801 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (136058743172489801246532004049496953610370759575801 : Int) * 1099511627776 < ((1085606128688 : Int)+1) * 137801515877134158549153641764941145829115003125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G039082F00LogArgument / pow2z q11EdgeS005G039082F00LogK)) = N3.frac (1085606128688) 1099511627776 := root129_rdn_cert (1085606128688 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082F00LogDown = N3.frac (67850383043) (68719476736) := by simp only [q11EdgeS005G039082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1085606128688 : Int) * 68719476736 = (67850383043 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G039082F00LogArgument / pow2z q11EdgeS005G039082F00LogK)) = q11EdgeS005G039082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G039082F00LogUp_exact : rup (q11EdgeS005G039082F00LogArgument / pow2z q11EdgeS005G039082F00LogK) = q11EdgeS005G039082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G039082F00LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G039082F00LogK]
  have hBridge16 : pow2z q11EdgeS005G039082F00LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G039082F00LogArgument = N3.frac (136058743172489801246532004049496953610370759575801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (137801515877134158549153641764941145829115003125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (136058743172489801246532004049496953610370759575801 : Int) * 8 * (137801515877134158549153641764941145829115003125000 : Int) = (136058743172489801246532004049496953610370759575801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082F00LogArgument / pow2z q11EdgeS005G039082F00LogK) = N3.frac (136058743172489801246532004049496953610370759575801) (137801515877134158549153641764941145829115003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (137801515877134158549153641764941145829115003125000 : Nat) := by decide +kernel
  have hInt25 : ((1085606128689 : Int)-1) * 137801515877134158549153641764941145829115003125000 < (136058743172489801246532004049496953610370759575801 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (136058743172489801246532004049496953610370759575801 : Int) * 1099511627776 ≤ (1085606128689 : Int) * 137801515877134158549153641764941145829115003125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G039082F00LogArgument / pow2z q11EdgeS005G039082F00LogK)) = N3.frac (1085606128689) 1099511627776 := root129_rup_cert (1085606128689 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G039082F00LogUp = N3.frac (1085606128689) (1099511627776) := by simp only [q11EdgeS005G039082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1085606128689 : Int) * 1099511627776 = (1085606128689 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G039082F00LogArgument / pow2z q11EdgeS005G039082F00LogK)) = q11EdgeS005G039082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G039082F00LogY_exact : logCoordinate q11EdgeS005G039082F00LogDown = q11EdgeS005G039082F00LogY := by
  have hBridge1 : q11EdgeS005G039082F00LogDown = N3.frac (67850383043) (68719476736) := by simp only [q11EdgeS005G039082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((67850383043 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-869093693 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082F00LogDown - (1 : Rat)) = N3.frac (-869093693) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((67850383043 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (136569859779 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082F00LogDown + (1 : Rat)) = N3.frac (136569859779) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-869093693 : Int) * 68719476736 * (136569859779 : Int) = (-869093693 : Int) * 68719476736 * (136569859779 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082F00LogDown - (1 : Rat)) / (q11EdgeS005G039082F00LogDown + (1 : Rat))) = N3.frac (-869093693) (136569859779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082F00LogDown = ((q11EdgeS005G039082F00LogDown - (1 : Rat)) / (q11EdgeS005G039082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082F00LogDown = N3.frac (-869093693) (136569859779) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-869093693 : Int) * 136569859779 = (-869093693 : Int) * 136569859779 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082F00LogDown = q11EdgeS005G039082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082F00LogH0 : Rat := ((96554544138140015556057605059714203530745284756925492441715906753876428720953555492420366355072160515580519428748 : Rat) / 96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265)
def q11EdgeS005G039082F00LogH1 : Rat := ((1725625008594768226254691285186547492455668984618457420634206576597462640419939144716589267 : Rat) / 5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665)
def q11EdgeS005G039082F00LogH2 : Rat := ((55512394341534430510382156096829160577716404224935452097407497032288 : Rat) / 277553942799063568078034359508563751798609953058356110214891061002065)
def q11EdgeS005G039082F00LogH3 : Rat := ((425190261804454575578834306446268745197627375 : Rat) / 2976238084836650272845993161371182181445050293)
def q11EdgeS005G039082F00LogH4 : Rat := ((2532980129817751266932 : Rat) / 22796065844512549024139)
def q11EdgeS005G039082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082F00LogP1 : Rat := ((755323847212378249 : Rat) / 18651326600055721928841)
def q11EdgeS005G039082F00LogP2 : Rat := ((570514114167708121152712326648306001 : Rat) / 347871983941946135787194005874553761467603281)
def q11EdgeS005G039082F00LogP3 : Rat := ((430922915602115289838932692161812010242789114308572249 : Rat) / 6488273987510576916109894118382009782305167733831701277750700127321)
def q11EdgeS005G039082F00LogP4 : Rat := ((325486354464564696328214677369846611257568537231807153165237322932612001 : Rat) / 121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961)
def q11EdgeS005G039082F00LogP5 : Rat := ((245847605469306853645591467506259346690888124105557403625667791720349728667563528768766249 : Rat) / 2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201)
def q11EdgeS005G039082F00LogP6 : Rat := ((185694559191027777089468334648153288760588094336117816238304116937214882303854841708561941974611604852918001 : Rat) / 42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041)
theorem q11EdgeS005G039082F00LogH6_exact : hsum (q11EdgeS005G039082F00LogY ^ 2) 6 0 = q11EdgeS005G039082F00LogH6 := by
  have hBridge1 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge8 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082F00LogH5_exact : hsum (q11EdgeS005G039082F00LogY ^ 2) 5 1 = q11EdgeS005G039082F00LogH5 := by
  have hBridge1 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge8 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (755323847212378249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18651326600055721928841 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH6)) = q11EdgeS005G039082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 5 0 q11EdgeS005G039082F00LogH6 q11EdgeS005G039082F00LogH5 q11EdgeS005G039082F00LogH6_exact hBridge32
theorem q11EdgeS005G039082F00LogH4_exact : hsum (q11EdgeS005G039082F00LogY ^ 2) 4 2 = q11EdgeS005G039082F00LogH4 := by
  have hBridge1 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge8 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F00LogH4 = N3.frac (2532980129817751266932) (22796065844512549024139) := by simp only [q11EdgeS005G039082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (205164592600612941217251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (755323847212378249 : Int) * (1 : Int) * (205164592600612941217251 : Int) = (755323847212378249 : Int) * 18651326600055721928841 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH5) = N3.frac (755323847212378249) (205164592600612941217251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (205164592600612941217251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22796065844512549024139 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 205164592600612941217251 + (755323847212378249 : Int) * 9) * (22796065844512549024139 : Int) = (2532980129817751266932 : Int) * 9 * 205164592600612941217251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH5)) = N3.frac (2532980129817751266932) (22796065844512549024139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22796065844512549024139 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22796065844512549024139 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2532980129817751266932 : Int) * 22796065844512549024139 = (2532980129817751266932 : Int) * 22796065844512549024139 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH5)) = q11EdgeS005G039082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 4 1 q11EdgeS005G039082F00LogH5 q11EdgeS005G039082F00LogH4 q11EdgeS005G039082F00LogH5_exact hBridge32
theorem q11EdgeS005G039082F00LogH3_exact : hsum (q11EdgeS005G039082F00LogY ^ 2) 3 3 = q11EdgeS005G039082F00LogH3 := by
  have hBridge1 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge8 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F00LogH3 = N3.frac (425190261804454575578834306446268745197627375) (2976238084836650272845993161371182181445050293) := by simp only [q11EdgeS005G039082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F00LogH4 = N3.frac (2532980129817751266932) (22796065844512549024139) := by simp only [q11EdgeS005G039082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22796065844512549024139 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (425176869262378610406570451624454597349292899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (755323847212378249 : Int) * (2532980129817751266932 : Int) * (425176869262378610406570451624454597349292899 : Int) = (1913220296566453180550688830592549762068 : Int) * 18651326600055721928841 * 22796065844512549024139 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH4) = N3.frac (1913220296566453180550688830592549762068) (425176869262378610406570451624454597349292899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (425176869262378610406570451624454597349292899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2976238084836650272845993161371182181445050293 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 425176869262378610406570451624454597349292899 + (1913220296566453180550688830592549762068 : Int) * 7) * (2976238084836650272845993161371182181445050293 : Int) = (425190261804454575578834306446268745197627375 : Int) * 7 * 425176869262378610406570451624454597349292899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH4)) = N3.frac (425190261804454575578834306446268745197627375) (2976238084836650272845993161371182181445050293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2976238084836650272845993161371182181445050293 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2976238084836650272845993161371182181445050293 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (425190261804454575578834306446268745197627375 : Int) * 2976238084836650272845993161371182181445050293 = (425190261804454575578834306446268745197627375 : Int) * 2976238084836650272845993161371182181445050293 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH4)) = q11EdgeS005G039082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 3 2 q11EdgeS005G039082F00LogH4 q11EdgeS005G039082F00LogH3 q11EdgeS005G039082F00LogH4_exact hBridge32
theorem q11EdgeS005G039082F00LogH2_exact : hsum (q11EdgeS005G039082F00LogY ^ 2) 2 4 = q11EdgeS005G039082F00LogH2 := by
  have hBridge1 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge8 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F00LogH2 = N3.frac (55512394341534430510382156096829160577716404224935452097407497032288) (277553942799063568078034359508563751798609953058356110214891061002065) := by simp only [q11EdgeS005G039082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F00LogH3 = N3.frac (425190261804454575578834306446268745197627375) (2976238084836650272845993161371182181445050293) := by simp only [q11EdgeS005G039082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2976238084836650272845993161371182181445050293 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55510788559812713615606871901712750359721990611671222042978212200413 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (755323847212378249 : Int) * (425190261804454575578834306446268745197627375 : Int) * (55510788559812713615606871901712750359721990611671222042978212200413 : Int) = (321156344343378955056839023282043598882722652846010885856966375 : Int) * 18651326600055721928841 * 2976238084836650272845993161371182181445050293 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH3) = N3.frac (321156344343378955056839023282043598882722652846010885856966375) (55510788559812713615606871901712750359721990611671222042978212200413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55510788559812713615606871901712750359721990611671222042978212200413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (277553942799063568078034359508563751798609953058356110214891061002065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55510788559812713615606871901712750359721990611671222042978212200413 + (321156344343378955056839023282043598882722652846010885856966375 : Int) * 5) * (277553942799063568078034359508563751798609953058356110214891061002065 : Int) = (55512394341534430510382156096829160577716404224935452097407497032288 : Int) * 5 * 55510788559812713615606871901712750359721990611671222042978212200413 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH3)) = N3.frac (55512394341534430510382156096829160577716404224935452097407497032288) (277553942799063568078034359508563751798609953058356110214891061002065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277553942799063568078034359508563751798609953058356110214891061002065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (277553942799063568078034359508563751798609953058356110214891061002065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55512394341534430510382156096829160577716404224935452097407497032288 : Int) * 277553942799063568078034359508563751798609953058356110214891061002065 = (55512394341534430510382156096829160577716404224935452097407497032288 : Int) * 277553942799063568078034359508563751798609953058356110214891061002065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH3)) = q11EdgeS005G039082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 2 3 q11EdgeS005G039082F00LogH3 q11EdgeS005G039082F00LogH2 q11EdgeS005G039082F00LogH3_exact hBridge32
theorem q11EdgeS005G039082F00LogH1_exact : hsum (q11EdgeS005G039082F00LogY ^ 2) 1 5 = q11EdgeS005G039082F00LogH1 := by
  have hBridge1 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge8 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F00LogH1 = N3.frac (1725625008594768226254691285186547492455668984618457420634206576597462640419939144716589267) (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665) := by simp only [q11EdgeS005G039082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F00LogH2 = N3.frac (55512394341534430510382156096829160577716404224935452097407497032288) (277553942799063568078034359508563751798609953058356110214891061002065) := by simp only [q11EdgeS005G039082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (277553942799063568078034359508563751798609953058356110214891061002065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (755323847212378249 : Int) * (55512394341534430510382156096829160577716404224935452097407497032288 : Int) * (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 : Int) = (41929835262018443044108613908218644702030748489820537352766042839539637031126021903712 : Int) * 18651326600055721928841 * 277553942799063568078034359508563751798609953058356110214891061002065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH2) = N3.frac (41929835262018443044108613908218644702030748489820537352766042839539637031126021903712) (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 + (41929835262018443044108613908218644702030748489820537352766042839539637031126021903712 : Int) * 3) * (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 : Int) = (1725625008594768226254691285186547492455668984618457420634206576597462640419939144716589267 : Int) * 3 * 5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH2)) = N3.frac (1725625008594768226254691285186547492455668984618457420634206576597462640419939144716589267) (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1725625008594768226254691285186547492455668984618457420634206576597462640419939144716589267 : Int) * 5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 = (1725625008594768226254691285186547492455668984618457420634206576597462640419939144716589267 : Int) * 5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH2)) = q11EdgeS005G039082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 1 4 q11EdgeS005G039082F00LogH2 q11EdgeS005G039082F00LogH1 q11EdgeS005G039082F00LogH2_exact hBridge32
theorem q11EdgeS005G039082F00LogH0_exact : hsum (q11EdgeS005G039082F00LogY ^ 2) 0 6 = q11EdgeS005G039082F00LogH0 := by
  have hBridge1 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge8 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F00LogH0 = N3.frac (96554544138140015556057605059714203530745284756925492441715906753876428720953555492420366355072160515580519428748) (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265) := by simp only [q11EdgeS005G039082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F00LogH1 = N3.frac (1725625008594768226254691285186547492455668984618457420634206576597462640419939144716589267) (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665) := by simp only [q11EdgeS005G039082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (755323847212378249 : Int) * (1725625008594768226254691285186547492455668984618457420634206576597462640419939144716589267 : Int) * (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 : Int) = (1303405720337693618484026649777284327833297969223672775236002011303644914242819623708527230110816978777653483 : Int) * 18651326600055721928841 * 5176749236278518623434941529717917821432900861609902800290561431663869302348724056084056665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH1) = N3.frac (1303405720337693618484026649777284327833297969223672775236002011303644914242819623708527230110816978777653483) (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 + (1303405720337693618484026649777284327833297969223672775236002011303644914242819623708527230110816978777653483 : Int) * 1) * (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 : Int) = (96554544138140015556057605059714203530745284756925492441715906753876428720953555492420366355072160515580519428748 : Int) * 1 * 96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH1)) = N3.frac (96554544138140015556057605059714203530745284756925492441715906753876428720953555492420366355072160515580519428748) (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (96554544138140015556057605059714203530745284756925492441715906753876428720953555492420366355072160515580519428748 : Int) * 96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 = (96554544138140015556057605059714203530745284756925492441715906753876428720953555492420366355072160515580519428748 : Int) * 96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082F00LogY ^ 2) * q11EdgeS005G039082F00LogH1)) = q11EdgeS005G039082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 0 5 q11EdgeS005G039082F00LogH1 q11EdgeS005G039082F00LogH0 q11EdgeS005G039082F00LogH1_exact hBridge32
theorem q11EdgeS005G039082F00LogP0_exact : (q11EdgeS005G039082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082F00LogP0 := by
  have hBridge1 : q11EdgeS005G039082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082F00LogP1_exact : (q11EdgeS005G039082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082F00LogP1 := by
  have hBridge1 : q11EdgeS005G039082F00LogP1 = N3.frac (755323847212378249) (18651326600055721928841) := by simp only [q11EdgeS005G039082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge10 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (755323847212378249 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 1 * 18651326600055721928841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F00LogP0 * (q11EdgeS005G039082F00LogY ^ 2)) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (755323847212378249 : Int) * 18651326600055721928841 = (755323847212378249 : Int) * 18651326600055721928841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F00LogP0 * (q11EdgeS005G039082F00LogY ^ 2)) = q11EdgeS005G039082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 0 q11EdgeS005G039082F00LogP0 q11EdgeS005G039082F00LogP1 q11EdgeS005G039082F00LogP0_exact hBridge19
theorem q11EdgeS005G039082F00LogP2_exact : (q11EdgeS005G039082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082F00LogP2 := by
  have hBridge1 : q11EdgeS005G039082F00LogP2 = N3.frac (570514114167708121152712326648306001) (347871983941946135787194005874553761467603281) := by simp only [q11EdgeS005G039082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F00LogP1 = N3.frac (755323847212378249) (18651326600055721928841) := by simp only [q11EdgeS005G039082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge10 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge9.trans hBridge8
  have hInt11 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (347871983941946135787194005874553761467603281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (755323847212378249 : Int) * (755323847212378249 : Int) * (347871983941946135787194005874553761467603281 : Int) = (570514114167708121152712326648306001 : Int) * 18651326600055721928841 * 18651326600055721928841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F00LogP1 * (q11EdgeS005G039082F00LogY ^ 2)) = N3.frac (570514114167708121152712326648306001) (347871983941946135787194005874553761467603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (347871983941946135787194005874553761467603281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (347871983941946135787194005874553761467603281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (570514114167708121152712326648306001 : Int) * 347871983941946135787194005874553761467603281 = (570514114167708121152712326648306001 : Int) * 347871983941946135787194005874553761467603281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F00LogP1 * (q11EdgeS005G039082F00LogY ^ 2)) = q11EdgeS005G039082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 1 q11EdgeS005G039082F00LogP1 q11EdgeS005G039082F00LogP2 q11EdgeS005G039082F00LogP1_exact hBridge19
theorem q11EdgeS005G039082F00LogP3_exact : (q11EdgeS005G039082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082F00LogP3 := by
  have hBridge1 : q11EdgeS005G039082F00LogP3 = N3.frac (430922915602115289838932692161812010242789114308572249) (6488273987510576916109894118382009782305167733831701277750700127321) := by simp only [q11EdgeS005G039082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F00LogP2 = N3.frac (570514114167708121152712326648306001) (347871983941946135787194005874553761467603281) := by simp only [q11EdgeS005G039082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge10 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge9.trans hBridge8
  have hInt11 : (347871983941946135787194005874553761467603281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6488273987510576916109894118382009782305167733831701277750700127321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (570514114167708121152712326648306001 : Int) * (755323847212378249 : Int) * (6488273987510576916109894118382009782305167733831701277750700127321 : Int) = (430922915602115289838932692161812010242789114308572249 : Int) * 347871983941946135787194005874553761467603281 * 18651326600055721928841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F00LogP2 * (q11EdgeS005G039082F00LogY ^ 2)) = N3.frac (430922915602115289838932692161812010242789114308572249) (6488273987510576916109894118382009782305167733831701277750700127321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6488273987510576916109894118382009782305167733831701277750700127321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6488273987510576916109894118382009782305167733831701277750700127321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (430922915602115289838932692161812010242789114308572249 : Int) * 6488273987510576916109894118382009782305167733831701277750700127321 = (430922915602115289838932692161812010242789114308572249 : Int) * 6488273987510576916109894118382009782305167733831701277750700127321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F00LogP2 * (q11EdgeS005G039082F00LogY ^ 2)) = q11EdgeS005G039082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 2 q11EdgeS005G039082F00LogP2 q11EdgeS005G039082F00LogP3 q11EdgeS005G039082F00LogP2_exact hBridge19
theorem q11EdgeS005G039082F00LogP4_exact : (q11EdgeS005G039082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082F00LogP4 := by
  have hBridge1 : q11EdgeS005G039082F00LogP4 = N3.frac (325486354464564696328214677369846611257568537231807153165237322932612001) (121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961) := by simp only [q11EdgeS005G039082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F00LogP3 = N3.frac (430922915602115289838932692161812010242789114308572249) (6488273987510576916109894118382009782305167733831701277750700127321) := by simp only [q11EdgeS005G039082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge10 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge9.trans hBridge8
  have hInt11 : (6488273987510576916109894118382009782305167733831701277750700127321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (430922915602115289838932692161812010242789114308572249 : Int) * (755323847212378249 : Int) * (121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961 : Int) = (325486354464564696328214677369846611257568537231807153165237322932612001 : Int) * 6488273987510576916109894118382009782305167733831701277750700127321 * 18651326600055721928841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F00LogP3 * (q11EdgeS005G039082F00LogY ^ 2)) = N3.frac (325486354464564696328214677369846611257568537231807153165237322932612001) (121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (325486354464564696328214677369846611257568537231807153165237322932612001 : Int) * 121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961 = (325486354464564696328214677369846611257568537231807153165237322932612001 : Int) * 121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F00LogP3 * (q11EdgeS005G039082F00LogY ^ 2)) = q11EdgeS005G039082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 3 q11EdgeS005G039082F00LogP3 q11EdgeS005G039082F00LogP4 q11EdgeS005G039082F00LogP3_exact hBridge19
theorem q11EdgeS005G039082F00LogP5_exact : (q11EdgeS005G039082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082F00LogP5 := by
  have hBridge1 : q11EdgeS005G039082F00LogP5 = N3.frac (245847605469306853645591467506259346690888124105557403625667791720349728667563528768766249) (2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201) := by simp only [q11EdgeS005G039082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F00LogP4 = N3.frac (325486354464564696328214677369846611257568537231807153165237322932612001) (121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961) := by simp only [q11EdgeS005G039082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge10 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge9.trans hBridge8
  have hInt11 : (121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (325486354464564696328214677369846611257568537231807153165237322932612001 : Int) * (755323847212378249 : Int) * (2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201 : Int) = (245847605469306853645591467506259346690888124105557403625667791720349728667563528768766249 : Int) * 121014917211705630158219412383016260760769111050621104422376760740194347327632510401964961 * 18651326600055721928841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F00LogP4 * (q11EdgeS005G039082F00LogY ^ 2)) = N3.frac (245847605469306853645591467506259346690888124105557403625667791720349728667563528768766249) (2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (245847605469306853645591467506259346690888124105557403625667791720349728667563528768766249 : Int) * 2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201 = (245847605469306853645591467506259346690888124105557403625667791720349728667563528768766249 : Int) * 2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F00LogP4 * (q11EdgeS005G039082F00LogY ^ 2)) = q11EdgeS005G039082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 4 q11EdgeS005G039082F00LogP4 q11EdgeS005G039082F00LogP5 q11EdgeS005G039082F00LogP4_exact hBridge19
theorem q11EdgeS005G039082F00LogP6_exact : (q11EdgeS005G039082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082F00LogP6 := by
  have hBridge1 : q11EdgeS005G039082F00LogP6 = N3.frac (185694559191027777089468334648153288760588094336117816238304116937214882303854841708561941974611604852918001) (42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041) := by simp only [q11EdgeS005G039082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F00LogP5 = N3.frac (245847605469306853645591467506259346690888124105557403625667791720349728667563528768766249) (2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201) := by simp only [q11EdgeS005G039082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge10 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge9.trans hBridge8
  have hInt11 : (2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (245847605469306853645591467506259346690888124105557403625667791720349728667563528768766249 : Int) * (755323847212378249 : Int) * (42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041 : Int) = (185694559191027777089468334648153288760588094336117816238304116937214882303854841708561941974611604852918001 : Int) * 2257088744394226235745330102071635938227940423715860828364846848744899027751568348195246546624879083863417340201 * 18651326600055721928841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F00LogP5 * (q11EdgeS005G039082F00LogY ^ 2)) = N3.frac (185694559191027777089468334648153288760588094336117816238304116937214882303854841708561941974611604852918001) (42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (185694559191027777089468334648153288760588094336117816238304116937214882303854841708561941974611604852918001 : Int) * 42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041 = (185694559191027777089468334648153288760588094336117816238304116937214882303854841708561941974611604852918001 : Int) * 42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F00LogP5 * (q11EdgeS005G039082F00LogY ^ 2)) = q11EdgeS005G039082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00LogY ^ 2) 5 q11EdgeS005G039082F00LogP5 q11EdgeS005G039082F00LogP6 q11EdgeS005G039082F00LogP5_exact hBridge19
def q11EdgeS005G039082F00LogPositive : QI := ⟨((-2300364333195 : Rat) / 1099511627776), ((-2300364333193 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082F00LogPositive_exact : logPos q11EdgeS005G039082F00LogArgument q11EdgeS005G039082F00LogK = q11EdgeS005G039082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082F00LogArgument q11EdgeS005G039082F00LogK q11EdgeS005G039082F00LogDown q11EdgeS005G039082F00LogUp q11EdgeS005G039082F00LogY q11EdgeS005G039082F00LogH0 q11EdgeS005G039082F00LogP6 q11EdgeS005G039082F00LogPositive
    q11EdgeS005G039082F00LogDown_exact q11EdgeS005G039082F00LogUp_exact q11EdgeS005G039082F00LogY_exact q11EdgeS005G039082F00LogH0_exact q11EdgeS005G039082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F00LogDown = N3.frac (67850383043) (68719476736) := by simp only [q11EdgeS005G039082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082F00LogUp = N3.frac (1085606128689) (1099511627776) := by simp only [q11EdgeS005G039082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082F00LogY = N3.frac (-869093693) (136569859779) := by simp only [q11EdgeS005G039082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082F00LogH0 = N3.frac (96554544138140015556057605059714203530745284756925492441715906753876428720953555492420366355072160515580519428748) (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265) := by simp only [q11EdgeS005G039082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082F00LogP6 = N3.frac (185694559191027777089468334648153288760588094336117816238304116937214882303854841708561941974611604852918001) (42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041) := by simp only [q11EdgeS005G039082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (67850383043 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (136569859779 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-869093693 : Int) * 1 < (0 : Int) * 136569859779 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G039082F00LogY) = N3.frac (869093693) (136569859779) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-869093693) (136569859779))
  have hInt18 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-869093693 : Int) * (96554544138140015556057605059714203530745284756925492441715906753876428720953555492420366355072160515580519428748 : Int) * (13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435 : Int) = (-83914945340947608270691552502082502671089058571732983552014464657570107502744792024388049703942613263974657669188849686364 : Int) * 136569859779 * 96553240732419677862439121033064426246417451458956268768940670751865125076039312672796657827842049698601741775265 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogH0) = N3.frac (-83914945340947608270691552502082502671089058571732983552014464657570107502744792024388049703942613263974657669188849686364) (13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-83914945340947608270691552502082502671089058571732983552014464657570107502744792024388049703942613263974657669188849686364 : Int) * (13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435 : Int) = (-167829890681895216541383105004165005342178117143465967104028929315140215005489584048776099407885226527949315338377699372728 : Int) * 1 * 13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogH0)) = N3.frac (-167829890681895216541383105004165005342178117143465967104028929315140215005489584048776099407885226527949315338377699372728) (13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5749276895473465588892749909332266772199839332343607688052844366268588486558708863055746031170115322376705712213206657226584886079893000233473939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (869093693 : Int) * (185694559191027777089468334648153288760588094336117816238304116937214882303854841708561941974611604852918001 : Int) * (5749276895473465588892749909332266772199839332343607688052844366268588486558708863055746031170115322376705712213206657226584886079893000233473939 : Int) = (161385970217337423256266826365923397359034899758409016197643093046067931196017552516424527869966911902279227315267693 : Int) * 136569859779 * 42097699337006402015577703270508875054732433052501301477907585120803117161108591278198166884347030917490869105223427258993765610637041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) = N3.frac (161385970217337423256266826365923397359034899758409016197643093046067931196017552516424527869966911902279227315267693) (5749276895473465588892749909332266772199839332343607688052844366268588486558708863055746031170115322376705712213206657226584886079893000233473939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (136569859779 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-869093693 : Int) * (-869093693 : Int) * (18651326600055721928841 : Int) = (755323847212378249 : Int) * 136569859779 * 136569859779 := by decide +kernel
  have hBridge37 : (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) = N3.frac (755323847212378249) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G039082F00LogY ^ 2) = (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogY) := pow_two q11EdgeS005G039082F00LogY
  have hBridge39 : (q11EdgeS005G039082F00LogY ^ 2) = N3.frac (755323847212378249) (18651326600055721928841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 18651326600055721928841 - (755323847212378249 : Int) * 1) * (18651326600055721928841 : Int) = (18650571276208509550592 : Int) * 1 * 18651326600055721928841 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2)) = N3.frac (18650571276208509550592) (18651326600055721928841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5749276895473465588892749909332266772199839332343607688052844366268588486558708863055746031170115322376705712213206657226584886079893000233473939 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (18651326600055721928841 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5749044066676002716594678787613336390281152226058649794867073404152661833906979666617545319878500096312327382243459691794827668601282187407392768 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (18650571276208509550592 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (161385970217337423256266826365923397359034899758409016197643093046067931196017552516424527869966911902279227315267693 : Int) * 18651326600055721928841 * (5749044066676002716594678787613336390281152226058649794867073404152661833906979666617545319878500096312327382243459691794827668601282187407392768 : Int) = (161385970217337423256266826365923397359034899758409016197643093046067931196017552516424527869966911902279227315267693 : Int) * 5749276895473465588892749909332266772199839332343607688052844366268588486558708863055746031170115322376705712213206657226584886079893000233473939 * (18650571276208509550592 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) / ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2))) = N3.frac (161385970217337423256266826365923397359034899758409016197643093046067931196017552516424527869966911902279227315267693) (5749044066676002716594678787613336390281152226058649794867073404152661833906979666617545319878500096312327382243459691794827668601282187407392768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5749044066676002716594678787613336390281152226058649794867073404152661833906979666617545319878500096312327382243459691794827668601282187407392768 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2874522033338001358297339393806668195140576113029324897433536702076330916953489833308772659939250048156163691121729845897413834300641093703696384 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (161385970217337423256266826365923397359034899758409016197643093046067931196017552516424527869966911902279227315267693 : Int) * (2874522033338001358297339393806668195140576113029324897433536702076330916953489833308772659939250048156163691121729845897413834300641093703696384 : Int) = (161385970217337423256266826365923397359034899758409016197643093046067931196017552516424527869966911902279227315267693 : Int) * 1 * 5749044066676002716594678787613336390281152226058649794867073404152661833906979666617545319878500096312327382243459691794827668601282187407392768 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) / ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2)))) = N3.frac (161385970217337423256266826365923397359034899758409016197643093046067931196017552516424527869966911902279227315267693) (2874522033338001358297339393806668195140576113029324897433536702076330916953489833308772659939250048156163691121729845897413834300641093703696384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge61 : (q11EdgeS005G039082F00LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS005G039082F00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G039082F00LogK : Rat) = N3.frac (-3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-3 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G039082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1085606128689 : Int) * 68719476736 - (67850383043 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G039082F00LogUp - q11EdgeS005G039082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1085606128688 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (67850383043 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (1085606128688 : Int) = (1 : Int) * 1099511627776 * (67850383043 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082F00LogUp - q11EdgeS005G039082F00LogDown) / q11EdgeS005G039082F00LogDown) = N3.frac (1) (1085606128688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2874522033338001358297339393806668195140576113029324897433536702076330916953489833308772659939250048156163691121729845897413834300641093703696384 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-167829890681895216541383105004165005342178117143465967104028929315140215005489584048776099407885226527949315338377699372728 : Int) * 2874522033338001358297339393806668195140576113029324897433536702076330916953489833308772659939250048156163691121729845897413834300641093703696384 - (161385970217337423256266826365923397359034899758409016197643093046067931196017552516424527869966911902279227315267693 : Int) * 13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435) * (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 : Int) = (-14085555022984361012777278248037723645246709758569829840819344509694869188448088912265575680233528095836178818555667988765615847181209296492809197 : Int) * 13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435 * 2874522033338001358297339393806668195140576113029324897433536702076330916953489833308772659939250048156163691121729845897413834300641093703696384 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) / ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2))))) = N3.frac (-14085555022984361012777278248037723645246709758569829840819344509694869188448088912265575680233528095836178818555667988765615847181209296492809197) (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G039082F00LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-14085555022984361012777278248037723645246709758569829840819344509694869188448088912265575680233528095836178818555667988765615847181209296492809197 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840) * (105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000 : Int) = (-220812297681125737780249229009563561568736792592683474329191046750030782876367392238003128280601003108340097176103360392062752940515677875029405828168737265428061 : Int) * 1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) / ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2))))) + ((q11EdgeS005G039082F00LogK : Rat) * L2.hi)) = N3.frac (-220812297681125737780249229009563561568736792592683474329191046750030782876367392238003128280601003108340097176103360392062752940515677875029405828168737265428061) (105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2874522033338001358297339393806668195140576113029324897433536702076330916953489833308772659939250048156163691121729845897413834300641093703696384 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-167829890681895216541383105004165005342178117143465967104028929315140215005489584048776099407885226527949315338377699372728 : Int) * 2874522033338001358297339393806668195140576113029324897433536702076330916953489833308772659939250048156163691121729845897413834300641093703696384 + (161385970217337423256266826365923397359034899758409016197643093046067931196017552516424527869966911902279227315267693 : Int) * 13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435) * (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 : Int) = (-14085555022984361012777278123770526577896893851244373539058328543237996374473146440080394034761221074902663380908781528891093682426204263736685587 : Int) * 13186262548034586665053661210409618315146318646848196599467264354952426634354985644415377267328231449497989086613107580566435 * 2874522033338001358297339393806668195140576113029324897433536702076330916953489833308772659939250048156163691121729845897413834300641093703696384 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) / ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2))))) = N3.frac (-14085555022984361012777278123770526577896893851244373539058328543237996374473146440080394034761221074902663380908781528891093682426204263736685587) (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1085606128688 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-14085555022984361012777278123770526577896893851244373539058328543237996374473146440080394034761221074902663380908781528891093682426204263736685587 : Int) * 1085606128688 + (1 : Int) * 1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840) * (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 : Int) = (-14085555021964938817572270905311429320188978313551244458284184941554770768785216695533301793609577527654484520192755831485265930083878841091109907 : Int) * 1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 * 1085606128688 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) / ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2))))) + ((q11EdgeS005G039082F00LogUp - q11EdgeS005G039082F00LogDown) / q11EdgeS005G039082F00LogDown)) = N3.frac (-14085555021964938817572270905311429320188978313551244458284184941554770768785216695533301793609577527654484520192755831485265930083878841091109907) (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G039082F00LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-14085555021964938817572270905311429320188978313551244458284184941554770768785216695533301793609577527654484520192755831485265930083878841091109907 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840) * (105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000 : Int) = (-220812297681028518103418452767189934297667155442408693374074533976642018621206239674180340414418176939740651192160112981965562180824160195107949274841440010557859 : Int) * 1106690982835130522944475666615567255129121803516290085511911630299387403027093585823877474076611268540123021081865990670504326205746821075923107840 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) / ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2))))) + ((q11EdgeS005G039082F00LogUp - q11EdgeS005G039082F00LogDown) / q11EdgeS005G039082F00LogDown)) + ((q11EdgeS005G039082F00LogK : Rat) * L2.lo)) = N3.frac (-220812297681028518103418452767189934297667155442408693374074533976642018621206239674180340414418176939740651192160112981965562180824160195107949274841440010557859) (105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-2300364333195 : Int) * 105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000 ≤ (-220812297681125737780249229009563561568736792592683474329191046750030782876367392238003128280601003108340097176103360392062752940515677875029405828168737265428061 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-220812297681125737780249229009563561568736792592683474329191046750030782876367392238003128280601003108340097176103360392062752940515677875029405828168737265428061 : Int) * 1099511627776 < ((-2300364333195 : Int)+1) * 105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) / ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2))))) + ((q11EdgeS005G039082F00LogK : Rat) * L2.hi))) = N3.frac (-2300364333195) 1099511627776 := root129_rdn_cert (-2300364333195 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-2300364333193 : Int)-1) * 105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000 < (-220812297681028518103418452767189934297667155442408693374074533976642018621206239674180340414418176939740651192160112981965562180824160195107949274841440010557859 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-220812297681028518103418452767189934297667155442408693374074533976642018621206239674180340414418176939740651192160112981965562180824160195107949274841440010557859 : Int) * 1099511627776 ≤ (-2300364333193 : Int) * 105542276652825405401656691228443837654983692504529007483664668111742725661000593740833041579877020696651746853052710597086365337919885737984000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) / ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2))))) + ((q11EdgeS005G039082F00LogUp - q11EdgeS005G039082F00LogDown) / q11EdgeS005G039082F00LogDown)) + ((q11EdgeS005G039082F00LogK : Rat) * L2.lo))) = N3.frac (-2300364333193) 1099511627776 := root129_rup_cert (-2300364333193 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G039082F00LogPositive.lo = N3.frac (-2300364333195) (1099511627776) := by simp only [q11EdgeS005G039082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G039082F00LogPositive.hi = N3.frac (-2300364333193) (1099511627776) := by simp only [q11EdgeS005G039082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-2300364333195 : Int) * 1099511627776 = (-2300364333195 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) / ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2))))) + ((q11EdgeS005G039082F00LogK : Rat) * L2.hi))) = q11EdgeS005G039082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-2300364333193 : Int) * 1099511627776 = (-2300364333193 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G039082F00LogY * q11EdgeS005G039082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F00LogY) * q11EdgeS005G039082F00LogP6) / ((1 : Rat) - (q11EdgeS005G039082F00LogY ^ 2))))) + ((q11EdgeS005G039082F00LogUp - q11EdgeS005G039082F00LogDown) / q11EdgeS005G039082F00LogDown)) + ((q11EdgeS005G039082F00LogK : Rat) * L2.lo))) = q11EdgeS005G039082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G039082F00LogValue : QI := ⟨((-2300364333195 : Rat) / 1099511627776), ((-2300364333193 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082F00LogValue_exact : logI q11EdgeS005G039082F00LogArgument = q11EdgeS005G039082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082F00LogArgument q11EdgeS005G039082F00LogK q11EdgeS005G039082F00LogPositive q11EdgeS005G039082F00LogValue q11EdgeS005G039082F00LogK_exact q11EdgeS005G039082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F00LogArgument = N3.frac (136058743172489801246532004049496953610370759575801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (136058743172489801246532004049496953610370759575801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082F00LogPositive.lo = N3.frac (-2300364333195) (1099511627776) := by simp only [q11EdgeS005G039082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082F00LogPositive.hi = N3.frac (-2300364333193) (1099511627776) := by simp only [q11EdgeS005G039082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082F00LogValue.lo = N3.frac (-2300364333195) (1099511627776) := by simp only [q11EdgeS005G039082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082F00LogValue.hi = N3.frac (-2300364333193) (1099511627776) := by simp only [q11EdgeS005G039082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-2300364333195 : Int) * 1099511627776 = (-2300364333195 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082F00LogPositive.lo = q11EdgeS005G039082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-2300364333193 : Int) * 1099511627776 = (-2300364333193 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082F00LogPositive.hi = q11EdgeS005G039082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082F00AtanMagnitude : Rat := ((3875683247390258597860967 : Rat) / 310994366790050000000000)
def q11EdgeS005G039082F00AtanReduced : Rat := ((310994366790050000000000 : Rat) / 3875683247390258597860967)
def q11EdgeS005G039082F00AtanRatio : Rat := ((310994366790050000000000 : Rat) / 3875683247390258597860967)
def q11EdgeS005G039082F00AtanDown : Rat := ((44113760159 : Rat) / 549755813888)
def q11EdgeS005G039082F00AtanUp : Rat := ((88227520319 : Rat) / 1099511627776)
def q11EdgeS005G039082F00AtanIndex : Nat := 0
theorem q11EdgeS005G039082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082F00AtanArgument = q11EdgeS005G039082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082F00AtanArgument = N3.frac (3875683247390258597860967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 310994366790050000000000 ≤ (3875683247390258597860967 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G039082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G039082F00AtanMagnitude = N3.frac (3875683247390258597860967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3875683247390258597860967 : Int) * 310994366790050000000000 = (3875683247390258597860967 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G039082F00AtanArgument = q11EdgeS005G039082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G039082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082F00AtanMagnitude = q11EdgeS005G039082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G039082F00AtanMagnitude = N3.frac (3875683247390258597860967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 310994366790050000000000 < (3875683247390258597860967 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3875683247390258597860967 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3875683247390258597860967 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 310994366790050000000000 * (3875683247390258597860967 : Int) = (310994366790050000000000 : Int) * 1 * (3875683247390258597860967 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082F00AtanMagnitude) = N3.frac (310994366790050000000000) (3875683247390258597860967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082F00AtanReduced = N3.frac (310994366790050000000000) (3875683247390258597860967) := by simp only [q11EdgeS005G039082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3875683247390258597860967 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3875683247390258597860967 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (310994366790050000000000 : Int) * 3875683247390258597860967 = (310994366790050000000000 : Int) * 3875683247390258597860967 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082F00AtanMagnitude) = q11EdgeS005G039082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082F00AtanIndex_exact : atIdx q11EdgeS005G039082F00AtanReduced = q11EdgeS005G039082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G039082F00AtanReduced = N3.frac (310994366790050000000000) (3875683247390258597860967) := by simp only [q11EdgeS005G039082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3875683247390258597860967 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (310994366790050000000000 : Int) * 8 < (1 : Int) * 3875683247390258597860967 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082F00AtanIndex]
theorem q11EdgeS005G039082F00AtanRatio_exact : (q11EdgeS005G039082F00AtanReduced - (q11EdgeS005G039082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082F00AtanReduced * ((q11EdgeS005G039082F00AtanIndex : Rat) / 4)) = q11EdgeS005G039082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G039082F00AtanReduced = N3.frac (310994366790050000000000) (3875683247390258597860967) := by simp only [q11EdgeS005G039082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3875683247390258597860967 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3875683247390258597860967 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((310994366790050000000000 : Int) * 1 - (0 : Int) * 3875683247390258597860967) * (3875683247390258597860967 : Int) = (310994366790050000000000 : Int) * 3875683247390258597860967 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082F00AtanReduced - ((q11EdgeS005G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (310994366790050000000000) (3875683247390258597860967) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3875683247390258597860967 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (310994366790050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3875683247390258597860967 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F00AtanReduced * ((q11EdgeS005G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082F00AtanReduced * ((q11EdgeS005G039082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3875683247390258597860967 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3875683247390258597860967 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (310994366790050000000000 : Int) * 1 * (3875683247390258597860967 : Int) = (310994366790050000000000 : Int) * 3875683247390258597860967 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082F00AtanReduced - ((q11EdgeS005G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082F00AtanReduced * ((q11EdgeS005G039082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (310994366790050000000000) (3875683247390258597860967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082F00AtanRatio = N3.frac (310994366790050000000000) (3875683247390258597860967) := by simp only [q11EdgeS005G039082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3875683247390258597860967 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3875683247390258597860967 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (310994366790050000000000 : Int) * 3875683247390258597860967 = (310994366790050000000000 : Int) * 3875683247390258597860967 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082F00AtanReduced - ((q11EdgeS005G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082F00AtanReduced * ((q11EdgeS005G039082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082F00AtanDown_exact : rdn q11EdgeS005G039082F00AtanRatio = q11EdgeS005G039082F00AtanDown := by
  have hBridge1 : q11EdgeS005G039082F00AtanRatio = N3.frac (310994366790050000000000) (3875683247390258597860967) := by simp only [q11EdgeS005G039082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3875683247390258597860967 : Nat) := by decide +kernel
  have hInt3 : (88227520318 : Int) * 3875683247390258597860967 ≤ (310994366790050000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (310994366790050000000000 : Int) * 1099511627776 < ((88227520318 : Int)+1) * 3875683247390258597860967 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082F00AtanRatio) = N3.frac (88227520318) 1099511627776 := root129_rdn_cert (88227520318 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88227520318 : Int) * 549755813888 = (44113760159 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082F00AtanRatio) = q11EdgeS005G039082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082F00AtanUp_exact : rup q11EdgeS005G039082F00AtanRatio = q11EdgeS005G039082F00AtanUp := by
  have hBridge1 : q11EdgeS005G039082F00AtanRatio = N3.frac (310994366790050000000000) (3875683247390258597860967) := by simp only [q11EdgeS005G039082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3875683247390258597860967 : Nat) := by decide +kernel
  have hInt3 : ((88227520319 : Int)-1) * 3875683247390258597860967 < (310994366790050000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (310994366790050000000000 : Int) * 1099511627776 ≤ (88227520319 : Int) * 3875683247390258597860967 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082F00AtanRatio) = N3.frac (88227520319) 1099511627776 := root129_rup_cert (88227520319 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082F00AtanUp = N3.frac (88227520319) (1099511627776) := by simp only [q11EdgeS005G039082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88227520319 : Int) * 1099511627776 = (88227520319 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082F00AtanRatio) = q11EdgeS005G039082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082F00AtanH0 : Rat := ((1245586747936362296196302230326898435815875569702136168821755309511489439677263329821022770249980604165641012876036256531 : Rat) / (495 * 2 ^ 390))
def q11EdgeS005G039082F00AtanH1 : Rat := ((1371416072564791873436470126058886313457868961798575071134970190182592279149219133539807771965229 : Rat) / (495 * 2 ^ 312))
def q11EdgeS005G039082F00AtanH2 : Rat := ((2720584190641261855915583829784128635720059755023890192375595230544694931 : Rat) / (495 * 2 ^ 234))
def q11EdgeS005G039082F00AtanH3 : Rat := ((8997992442179269834256710587689160827360603391679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G039082F00AtanH4 : Rat := ((3307031789421938249094455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G039082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082F00AtanP1 : Rat := ((1946023835365775705281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G039082F00AtanP2 : Rat := ((3787008767811723706615314611843812971288961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G039082F00AtanP3 : Rat := ((7369609326900790928459613420479357566913364223774910913424703041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G039082F00AtanP4 : Rat := ((14341435407482869876326760038912748864501463982641770261701794743133846920909760459521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G039082F00AtanP5 : Rat := ((27908775136320350784449329637989106674535992022950366088573692891460514618805034828046876541273060426430401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G039082F00AtanP6 : Rat := ((54311141631143128731115756052633998214547749946504826435953787615257417242277202910240970726282351659842111897690745539034647681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G039082F00AtanH6_exact : hsum (-q11EdgeS005G039082F00AtanDown ^ 2) 6 0 = q11EdgeS005G039082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge8 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (-1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082F00AtanH5_exact : hsum (-q11EdgeS005G039082F00AtanDown ^ 2) 5 1 = q11EdgeS005G039082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge8 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (-1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1946023835365775705281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH6)) = q11EdgeS005G039082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F00AtanDown ^ 2) 5 0 q11EdgeS005G039082F00AtanH6 q11EdgeS005G039082F00AtanH5 q11EdgeS005G039082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0b7e35be6aca8655 : q11EdgeS005G039082F00AtanH4 = N3.frac (3307031789421938249094455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanH4_exact : hsum (-q11EdgeS005G039082F00AtanDown ^ 2) 4 2 = q11EdgeS005G039082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge8 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (-1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F00AtanH4 = N3.frac (3307031789421938249094455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b7e35be6aca8655
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1946023835365775705281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1946023835365775705281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH5) = N3.frac (-1946023835365775705281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1946023835365775705281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307031789421938249094455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH5)) = N3.frac (3307031789421938249094455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307031789421938249094455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307031789421938249094455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH5)) = q11EdgeS005G039082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F00AtanDown ^ 2) 4 1 q11EdgeS005G039082F00AtanH5 q11EdgeS005G039082F00AtanH4 q11EdgeS005G039082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1a5d550b10c8fcd2 : q11EdgeS005G039082F00AtanH3 = N3.frac (8997992442179269834256710587689160827360603391679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanH3_exact : hsum (-q11EdgeS005G039082F00AtanDown ^ 2) 3 3 = q11EdgeS005G039082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge8 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (-1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F00AtanH3 = N3.frac (8997992442179269834256710587689160827360603391679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a5d550b10c8fcd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F00AtanH4 = N3.frac (3307031789421938249094455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b7e35be6aca8655
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1946023835365775705281 : Int) * (3307031789421938249094455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6435562686527424589798473534691479537211316855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH4) = N3.frac (-6435562686527424589798473534691479537211316855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6435562686527424589798473534691479537211316855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8997992442179269834256710587689160827360603391679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH4)) = N3.frac (8997992442179269834256710587689160827360603391679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8997992442179269834256710587689160827360603391679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8997992442179269834256710587689160827360603391679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH4)) = q11EdgeS005G039082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F00AtanDown ^ 2) 3 2 q11EdgeS005G039082F00AtanH4 q11EdgeS005G039082F00AtanH3 q11EdgeS005G039082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e7a369030caebb04 : q11EdgeS005G039082F00AtanH2 = N3.frac (2720584190641261855915583829784128635720059755023890192375595230544694931) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanH2_exact : hsum (-q11EdgeS005G039082F00AtanDown ^ 2) 2 4 = q11EdgeS005G039082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge8 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (-1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F00AtanH2 = N3.frac (2720584190641261855915583829784128635720059755023890192375595230544694931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e7a369030caebb04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F00AtanH3 = N3.frac (8997992442179269834256710587689160827360603391679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a5d550b10c8fcd2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1946023835365775705281 : Int) * (8997992442179269834256710587689160827360603391679 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2501472537560280781715898335514688690115879591116576693752872415965257 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH3) = N3.frac (-2501472537560280781715898335514688690115879591116576693752872415965257) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2501472537560280781715898335514688690115879591116576693752872415965257 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2720584190641261855915583829784128635720059755023890192375595230544694931 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH3)) = N3.frac (2720584190641261855915583829784128635720059755023890192375595230544694931) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2720584190641261855915583829784128635720059755023890192375595230544694931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2720584190641261855915583829784128635720059755023890192375595230544694931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH3)) = q11EdgeS005G039082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F00AtanDown ^ 2) 2 3 q11EdgeS005G039082F00AtanH3 q11EdgeS005G039082F00AtanH2 q11EdgeS005G039082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_79c356e5cbecfb58 : q11EdgeS005G039082F00AtanH1 = N3.frac (1371416072564791873436470126058886313457868961798575071134970190182592279149219133539807771965229) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanH1_exact : hsum (-q11EdgeS005G039082F00AtanDown ^ 2) 1 5 = q11EdgeS005G039082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge8 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (-1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F00AtanH1 = N3.frac (1371416072564791873436470126058886313457868961798575071134970190182592279149219133539807771965229) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_79c356e5cbecfb58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F00AtanH2 = N3.frac (2720584190641261855915583829784128635720059755023890192375595230544694931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e7a369030caebb04
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1946023835365775705281 : Int) * (2720584190641261855915583829784128635720059755023890192375595230544694931 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-5294321681107203107196207995707822907155437376611284494958971109072778482834345967179510630611 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH2) = N3.frac (-5294321681107203107196207995707822907155437376611284494958971109072778482834345967179510630611) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-5294321681107203107196207995707822907155437376611284494958971109072778482834345967179510630611 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371416072564791873436470126058886313457868961798575071134970190182592279149219133539807771965229 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH2)) = N3.frac (1371416072564791873436470126058886313457868961798575071134970190182592279149219133539807771965229) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371416072564791873436470126058886313457868961798575071134970190182592279149219133539807771965229 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371416072564791873436470126058886313457868961798575071134970190182592279149219133539807771965229 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH2)) = q11EdgeS005G039082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F00AtanDown ^ 2) 1 4 q11EdgeS005G039082F00AtanH2 q11EdgeS005G039082F00AtanH1 q11EdgeS005G039082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_48baf8f9895c8dc8 : q11EdgeS005G039082F00AtanH0 = N3.frac (1245586747936362296196302230326898435815875569702136168821755309511489439677263329821022770249980604165641012876036256531) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanH0_exact : hsum (-q11EdgeS005G039082F00AtanDown ^ 2) 0 6 = q11EdgeS005G039082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge8 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (-1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F00AtanH0 = N3.frac (1245586747936362296196302230326898435815875569702136168821755309511489439677263329821022770249980604165641012876036256531) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48baf8f9895c8dc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F00AtanH1 = N3.frac (1371416072564791873436470126058886313457868961798575071134970190182592279149219133539807771965229) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_79c356e5cbecfb58
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1946023835365775705281 : Int) * (1371416072564791873436470126058886313457868961798575071134970190182592279149219133539807771965229 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2668808365414805248697760045651249529050570386209181618846625535015026043768302348581184704773523335112961856883674349 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH1) = N3.frac (-2668808365414805248697760045651249529050570386209181618846625535015026043768302348581184704773523335112961856883674349) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2668808365414805248697760045651249529050570386209181618846625535015026043768302348581184704773523335112961856883674349 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245586747936362296196302230326898435815875569702136168821755309511489439677263329821022770249980604165641012876036256531 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH1)) = N3.frac (1245586747936362296196302230326898435815875569702136168821755309511489439677263329821022770249980604165641012876036256531) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245586747936362296196302230326898435815875569702136168821755309511489439677263329821022770249980604165641012876036256531 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245586747936362296196302230326898435815875569702136168821755309511489439677263329821022770249980604165641012876036256531 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082F00AtanDown ^ 2)) * q11EdgeS005G039082F00AtanH1)) = q11EdgeS005G039082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F00AtanDown ^ 2) 0 5 q11EdgeS005G039082F00AtanH1 q11EdgeS005G039082F00AtanH0 q11EdgeS005G039082F00AtanH1_exact hBridge33
theorem q11EdgeS005G039082F00AtanP0_exact : (q11EdgeS005G039082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G039082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_86dbc0ab2b74bd5c : q11EdgeS005G039082F00AtanP1 = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanP1_exact : (q11EdgeS005G039082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G039082F00AtanP1 = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_86dbc0ab2b74bd5c
  have hBridge2 : q11EdgeS005G039082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge10 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1946023835365775705281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F00AtanP0 * (q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1946023835365775705281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1946023835365775705281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F00AtanP0 * (q11EdgeS005G039082F00AtanDown ^ 2)) = q11EdgeS005G039082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00AtanDown ^ 2) 0 q11EdgeS005G039082F00AtanP0 q11EdgeS005G039082F00AtanP1 q11EdgeS005G039082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef7e38e44efe632d : q11EdgeS005G039082F00AtanP2 = N3.frac (3787008767811723706615314611843812971288961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanP2_exact : (q11EdgeS005G039082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G039082F00AtanP2 = N3.frac (3787008767811723706615314611843812971288961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ef7e38e44efe632d
  have hBridge2 : q11EdgeS005G039082F00AtanP1 = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_86dbc0ab2b74bd5c
  have hBridge3 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge10 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1946023835365775705281 : Int) * (1946023835365775705281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3787008767811723706615314611843812971288961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F00AtanP1 * (q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (3787008767811723706615314611843812971288961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3787008767811723706615314611843812971288961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3787008767811723706615314611843812971288961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F00AtanP1 * (q11EdgeS005G039082F00AtanDown ^ 2)) = q11EdgeS005G039082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00AtanDown ^ 2) 1 q11EdgeS005G039082F00AtanP1 q11EdgeS005G039082F00AtanP2 q11EdgeS005G039082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fed76ea5a4267df2 : q11EdgeS005G039082F00AtanP3 = N3.frac (7369609326900790928459613420479357566913364223774910913424703041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanP3_exact : (q11EdgeS005G039082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G039082F00AtanP3 = N3.frac (7369609326900790928459613420479357566913364223774910913424703041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fed76ea5a4267df2
  have hBridge2 : q11EdgeS005G039082F00AtanP2 = N3.frac (3787008767811723706615314611843812971288961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ef7e38e44efe632d
  have hBridge3 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge10 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3787008767811723706615314611843812971288961 : Int) * (1946023835365775705281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7369609326900790928459613420479357566913364223774910913424703041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F00AtanP2 * (q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (7369609326900790928459613420479357566913364223774910913424703041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7369609326900790928459613420479357566913364223774910913424703041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7369609326900790928459613420479357566913364223774910913424703041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F00AtanP2 * (q11EdgeS005G039082F00AtanDown ^ 2)) = q11EdgeS005G039082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00AtanDown ^ 2) 2 q11EdgeS005G039082F00AtanP2 q11EdgeS005G039082F00AtanP3 q11EdgeS005G039082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5abf6c19a5bde493 : q11EdgeS005G039082F00AtanP4 = N3.frac (14341435407482869876326760038912748864501463982641770261701794743133846920909760459521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanP4_exact : (q11EdgeS005G039082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G039082F00AtanP4 = N3.frac (14341435407482869876326760038912748864501463982641770261701794743133846920909760459521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5abf6c19a5bde493
  have hBridge2 : q11EdgeS005G039082F00AtanP3 = N3.frac (7369609326900790928459613420479357566913364223774910913424703041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fed76ea5a4267df2
  have hBridge3 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge10 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7369609326900790928459613420479357566913364223774910913424703041 : Int) * (1946023835365775705281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14341435407482869876326760038912748864501463982641770261701794743133846920909760459521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F00AtanP3 * (q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (14341435407482869876326760038912748864501463982641770261701794743133846920909760459521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14341435407482869876326760038912748864501463982641770261701794743133846920909760459521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14341435407482869876326760038912748864501463982641770261701794743133846920909760459521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F00AtanP3 * (q11EdgeS005G039082F00AtanDown ^ 2)) = q11EdgeS005G039082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00AtanDown ^ 2) 3 q11EdgeS005G039082F00AtanP3 q11EdgeS005G039082F00AtanP4 q11EdgeS005G039082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_efc81278a6762107 : q11EdgeS005G039082F00AtanP5 = N3.frac (27908775136320350784449329637989106674535992022950366088573692891460514618805034828046876541273060426430401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanP5_exact : (q11EdgeS005G039082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G039082F00AtanP5 = N3.frac (27908775136320350784449329637989106674535992022950366088573692891460514618805034828046876541273060426430401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_efc81278a6762107
  have hBridge2 : q11EdgeS005G039082F00AtanP4 = N3.frac (14341435407482869876326760038912748864501463982641770261701794743133846920909760459521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5abf6c19a5bde493
  have hBridge3 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge10 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14341435407482869876326760038912748864501463982641770261701794743133846920909760459521 : Int) * (1946023835365775705281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (27908775136320350784449329637989106674535992022950366088573692891460514618805034828046876541273060426430401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F00AtanP4 * (q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (27908775136320350784449329637989106674535992022950366088573692891460514618805034828046876541273060426430401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27908775136320350784449329637989106674535992022950366088573692891460514618805034828046876541273060426430401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (27908775136320350784449329637989106674535992022950366088573692891460514618805034828046876541273060426430401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F00AtanP4 * (q11EdgeS005G039082F00AtanDown ^ 2)) = q11EdgeS005G039082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00AtanDown ^ 2) 4 q11EdgeS005G039082F00AtanP4 q11EdgeS005G039082F00AtanP5 q11EdgeS005G039082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6866b53c800351ac : q11EdgeS005G039082F00AtanP6 = N3.frac (54311141631143128731115756052633998214547749946504826435953787615257417242277202910240970726282351659842111897690745539034647681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanP6_exact : (q11EdgeS005G039082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G039082F00AtanP6 = N3.frac (54311141631143128731115756052633998214547749946504826435953787615257417242277202910240970726282351659842111897690745539034647681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6866b53c800351ac
  have hBridge2 : q11EdgeS005G039082F00AtanP5 = N3.frac (27908775136320350784449329637989106674535992022950366088573692891460514618805034828046876541273060426430401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_efc81278a6762107
  have hBridge3 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44113760159 : Int) * (44113760159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1946023835365775705281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F00AtanDown ^ 2) = (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanDown) := pow_two q11EdgeS005G039082F00AtanDown
  have hBridge10 : (q11EdgeS005G039082F00AtanDown ^ 2) = N3.frac (1946023835365775705281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27908775136320350784449329637989106674535992022950366088573692891460514618805034828046876541273060426430401 : Int) * (1946023835365775705281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (54311141631143128731115756052633998214547749946504826435953787615257417242277202910240970726282351659842111897690745539034647681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F00AtanP5 * (q11EdgeS005G039082F00AtanDown ^ 2)) = N3.frac (54311141631143128731115756052633998214547749946504826435953787615257417242277202910240970726282351659842111897690745539034647681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54311141631143128731115756052633998214547749946504826435953787615257417242277202910240970726282351659842111897690745539034647681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (54311141631143128731115756052633998214547749946504826435953787615257417242277202910240970726282351659842111897690745539034647681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F00AtanP5 * (q11EdgeS005G039082F00AtanDown ^ 2)) = q11EdgeS005G039082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F00AtanDown ^ 2) 5 q11EdgeS005G039082F00AtanP5 q11EdgeS005G039082F00AtanP6 q11EdgeS005G039082F00AtanP5_exact hBridge19
def q11EdgeS005G039082F00AtanSeries : QI := ⟨((215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783 : Rat) / (6435 * 2 ^ 507)), ((215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS005G039082F00AtanShifted : QI := ⟨((215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783 : Rat) / (6435 * 2 ^ 507)), ((215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS005G039082F00AtanPositive : QI := ⟨((76662697049052600214246155052514815779647104089956133423489607490703659402301461737959704403880746348966845233772907331526767988767061037839541467066635191216225480371603 : Rat) / (122737884521484375 * 2 ^ 507)), ((76662697049099417527004458543938652710847078593822640000989666308418882311154404088844687888348134583891984349742271347309173641749965528633731803752326114768754399744621 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS005G039082F00AtanValue : QI := ⟨((1639069938983 : Rat) / 1099511627776), ((1639069938985 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1a8b00154299a4ae : q11EdgeS005G039082F00AtanSeries.lo = N3.frac (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4318f377bb197143 : q11EdgeS005G039082F00AtanSeries.hi = N3.frac (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanSeries_exact : atser q11EdgeS005G039082F00AtanRatio = q11EdgeS005G039082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082F00AtanRatio q11EdgeS005G039082F00AtanDown q11EdgeS005G039082F00AtanUp q11EdgeS005G039082F00AtanH0 q11EdgeS005G039082F00AtanP6 q11EdgeS005G039082F00AtanSeries
    q11EdgeS005G039082F00AtanDown_exact q11EdgeS005G039082F00AtanUp_exact q11EdgeS005G039082F00AtanH0_exact q11EdgeS005G039082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F00AtanDown = N3.frac (44113760159) (549755813888) := by simp only [q11EdgeS005G039082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082F00AtanUp = N3.frac (88227520319) (1099511627776) := by simp only [q11EdgeS005G039082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082F00AtanH0 = N3.frac (1245586747936362296196302230326898435815875569702136168821755309511489439677263329821022770249980604165641012876036256531) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48baf8f9895c8dc8
  have hBridge7 : q11EdgeS005G039082F00AtanP6 = N3.frac (54311141631143128731115756052633998214547749946504826435953787615257417242277202910240970726282351659842111897690745539034647681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6866b53c800351ac
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (44113760159 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (44113760159 : Int) * (1245586747936362296196302230326898435815875569702136168821755309511489439677263329821022770249980604165641012876036256531 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (54947515055693474529334194571317573763933790366427522021362047345174656596784092897210310882885404846565003950507294219196731348429 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanH0) = N3.frac (54947515055693474529334194571317573763933790366427522021362047345174656596784092897210310882885404846565003950507294219196731348429) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44113760159 : Int) * (54311141631143128731115756052633998214547749946504826435953787615257417242277202910240970726282351659842111897690745539034647681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2395868675877728025845302462971848777445793665793218993731588161267090273271607724175746987514559698836770476062769894662873620190699541279 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanP6) = N3.frac (2395868675877728025845302462971848777445793665793218993731588161267090273271607724175746987514559698836770476062769894662873620190699541279) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2395868675877728025845302462971848777445793665793218993731588161267090273271607724175746987514559698836770476062769894662873620190699541279 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2395868675877728025845302462971848777445793665793218993731588161267090273271607724175746987514559698836770476062769894662873620190699541279 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanP6) / (13 : Rat)) = N3.frac (2395868675877728025845302462971848777445793665793218993731588161267090273271607724175746987514559698836770476062769894662873620190699541279) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((54947515055693474529334194571317573763933790366427522021362047345174656596784092897210310882885404846565003950507294219196731348429 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2395868675877728025845302462971848777445793665793218993731588161267090273271607724175746987514559698836770476062769894662873620190699541279 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanH0) - ((q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanP6) / (13 : Rat))) = N3.frac (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((54947515055693474529334194571317573763933790366427522021362047345174656596784092897210310882885404846565003950507294219196731348429 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2395868675877728025845302462971848777445793665793218993731588161267090273271607724175746987514559698836770476062769894662873620190699541279 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215889276442098268907287443817241368690394777231162598185525619529959935008581065544948085823255525761956592354748107619077367374734221522423698025424074993 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanH0) + ((q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanP6) / (13 : Rat))) = N3.frac (215889276442098268907287443817241368690394777231162598185525619529959935008581065544948085823255525761956592354748107619077367374734221522423698025424074993) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((88227520319 : Int) * 549755813888 - (44113760159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082F00AtanUp - q11EdgeS005G039082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((215889276442098268907287443817241368690394777231162598185525619529959935008581065544948085823255525761956592354748107619077367374734221522423698025424074993 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanH0) + ((q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G039082F00AtanUp - q11EdgeS005G039082F00AtanDown)) = N3.frac (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082F00AtanSeries.lo = N3.frac (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a8b00154299a4ae
  have hBridge52 : q11EdgeS005G039082F00AtanSeries.hi = N3.frac (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4318f377bb197143
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanH0) - ((q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanP6) / (13 : Rat))) = q11EdgeS005G039082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanH0) + ((q11EdgeS005G039082F00AtanDown * q11EdgeS005G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G039082F00AtanUp - q11EdgeS005G039082F00AtanDown)) = q11EdgeS005G039082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ac134e86c985677e : q11EdgeS005G039082F00AtanShifted.lo = N3.frac (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be6823485cf6ea0f : q11EdgeS005G039082F00AtanShifted.hi = N3.frac (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanShifted_exact : atanS q11EdgeS005G039082F00AtanReduced = q11EdgeS005G039082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082F00AtanReduced q11EdgeS005G039082F00AtanRatio q11EdgeS005G039082F00AtanIndex q11EdgeS005G039082F00AtanSeries q11EdgeS005G039082F00AtanShifted
    q11EdgeS005G039082F00AtanIndex_exact q11EdgeS005G039082F00AtanRatio_exact q11EdgeS005G039082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F00AtanSeries.lo = N3.frac (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a8b00154299a4ae
  have hBridge5 : q11EdgeS005G039082F00AtanSeries.hi = N3.frac (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4318f377bb197143
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082F00AtanSeries.lo) = N3.frac (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082F00AtanSeries.hi) = N3.frac (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082F00AtanShifted.lo = N3.frac (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac134e86c985677e
  have hBridge17 : q11EdgeS005G039082F00AtanShifted.hi = N3.frac (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be6823485cf6ea0f
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082F00AtanSeries.lo) = q11EdgeS005G039082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082F00AtanSeries.hi) = q11EdgeS005G039082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cf515edac81b0714 : q11EdgeS005G039082F00AtanPositive.lo = N3.frac (76662697049052600214246155052514815779647104089956133423489607490703659402301461737959704403880746348966845233772907331526767988767061037839541467066635191216225480371603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ea4cd4e84f2bb56 : q11EdgeS005G039082F00AtanPositive.hi = N3.frac (76662697049099417527004458543938652710847078593822640000989666308418882311154404088844687888348134583891984349742271347309173641749965528633731803752326114768754399744621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F00AtanPositive_exact : atanP q11EdgeS005G039082F00AtanMagnitude = q11EdgeS005G039082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082F00AtanMagnitude q11EdgeS005G039082F00AtanReduced q11EdgeS005G039082F00AtanShifted q11EdgeS005G039082F00AtanPositive
    q11EdgeS005G039082F00AtanReduced_exact q11EdgeS005G039082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F00AtanMagnitude = N3.frac (3875683247390258597860967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 310994366790050000000000 < (3875683247390258597860967 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082F00AtanShifted.lo = N3.frac (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac134e86c985677e
  have hBridge24 : q11EdgeS005G039082F00AtanShifted.hi = N3.frac (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be6823485cf6ea0f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (215889276444550472510959735078098372861991337921774442551742549382960261550962567881289051614939384376850827075745847646148443011737664848045795207546386673 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76662697049052600214246155052514815779647104089956133423489607490703659402301461737959704403880746348966845233772907331526767988767061037839541467066635191216225480371603 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082F00AtanShifted.hi) = N3.frac (76662697049052600214246155052514815779647104089956133423489607490703659402301461737959704403880746348966845233772907331526767988767061037839541467066635191216225480371603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (215889276442095896997298324866495781840956435100872926849796484243156140736301411125577546931608591772438952940646259216306065232538505277539709232878208783 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76662697049099417527004458543938652710847078593822640000989666308418882311154404088844687888348134583891984349742271347309173641749965528633731803752326114768754399744621 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082F00AtanShifted.lo) = N3.frac (76662697049099417527004458543938652710847078593822640000989666308418882311154404088844687888348134583891984349742271347309173641749965528633731803752326114768754399744621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082F00AtanPositive.lo = N3.frac (76662697049052600214246155052514815779647104089956133423489607490703659402301461737959704403880746348966845233772907331526767988767061037839541467066635191216225480371603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf515edac81b0714
  have hBridge46 : q11EdgeS005G039082F00AtanPositive.hi = N3.frac (76662697049099417527004458543938652710847078593822640000989666308418882311154404088844687888348134583891984349742271347309173641749965528633731803752326114768754399744621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ea4cd4e84f2bb56
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (76662697049052600214246155052514815779647104089956133423489607490703659402301461737959704403880746348966845233772907331526767988767061037839541467066635191216225480371603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76662697049052600214246155052514815779647104089956133423489607490703659402301461737959704403880746348966845233772907331526767988767061037839541467066635191216225480371603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082F00AtanShifted.hi) = q11EdgeS005G039082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (76662697049099417527004458543938652710847078593822640000989666308418882311154404088844687888348134583891984349742271347309173641749965528633731803752326114768754399744621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76662697049099417527004458543938652710847078593822640000989666308418882311154404088844687888348134583891984349742271347309173641749965528633731803752326114768754399744621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082F00AtanShifted.lo) = q11EdgeS005G039082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082F00AtanValue_exact : atanI q11EdgeS005G039082F00AtanArgument = q11EdgeS005G039082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082F00AtanArgument q11EdgeS005G039082F00AtanMagnitude q11EdgeS005G039082F00AtanPositive q11EdgeS005G039082F00AtanValue
    q11EdgeS005G039082F00AtanMagnitude_exact q11EdgeS005G039082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F00AtanArgument = N3.frac (3875683247390258597860967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 310994366790050000000000 ≤ (3875683247390258597860967 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G039082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082F00AtanPositive.lo = N3.frac (76662697049052600214246155052514815779647104089956133423489607490703659402301461737959704403880746348966845233772907331526767988767061037839541467066635191216225480371603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf515edac81b0714
  have hBridge10 : q11EdgeS005G039082F00AtanPositive.hi = N3.frac (76662697049099417527004458543938652710847078593822640000989666308418882311154404088844687888348134583891984349742271347309173641749965528633731803752326114768754399744621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ea4cd4e84f2bb56
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1639069938983 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (76662697049052600214246155052514815779647104089956133423489607490703659402301461737959704403880746348966845233772907331526767988767061037839541467066635191216225480371603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7000596455879610263668380278980705291423865050036655269444219298101508358051127822713881340771782416626695132705557654506012367244133936083378859928295106028751896444928 rfl
  have hInt13 : (76662697049052600214246155052514815779647104089956133423489607490703659402301461737959704403880746348966845233772907331526767988767061037839541467066635191216225480371603 : Int) * 1099511627776 < ((1639069938983 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44425840462605919359219499845739999162956241312969013481349188791983015518570163096899993278654958919471829799816046488424439404906189560738322983425304893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS005G039082F00AtanPositive.lo) = N3.frac (1639069938983) 1099511627776 := root129_rdn_cert (1639069938983 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1639069938985 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (76662697049099417527004458543938652710847078593822640000989666308418882311154404088844687888348134583891984349742271347309173641749965528633731803752326114768754399744621 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7050339296374444956427500305528488553004411520731353920457616935601309710066182064714457291236243983253235340576947243953067168554434532515193259044543887170034410192895 rfl
  have hInt17 : (76662697049099417527004458543938652710847078593822640000989666308418882311154404088844687888348134583891984349742271347309173641749965528633731803752326114768754399744621 : Int) * 1099511627776 ≤ (1639069938985 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44376097622111084666460379819192215901375694842274314830335791154483214166555108854899417328190497352845289591944656898977384603595888964306508584309056112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS005G039082F00AtanPositive.hi) = N3.frac (1639069938985) 1099511627776 := root129_rup_cert (1639069938985 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G039082F00AtanValue.lo = N3.frac (1639069938983) (1099511627776) := by simp only [q11EdgeS005G039082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G039082F00AtanValue.hi = N3.frac (1639069938985) (1099511627776) := by simp only [q11EdgeS005G039082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1639069938983 : Int) * 1099511627776 = (1639069938983 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G039082F00AtanPositive.lo) = q11EdgeS005G039082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1639069938985 : Int) * 1099511627776 = (1639069938985 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G039082F00AtanPositive.hi) = q11EdgeS005G039082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G039082F00 : EV := ⟨⟨((-741751637041 : Rat) / 1099511627776), ((-46359477315 : Rat) / 68719476736)⟩, ⟨((-2300364333195 : Rat) / 2199023255552), ((-2300364333193 : Rat) / 2199023255552)⟩, ⟨((1639069938983 : Rat) / 1099511627776), ((1639069938985 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G039082F00AtU_exact : edge q11EdgeS005G039082F00U q11EdgeS005G039082Y = q11EdgeS005G039082F00 := by
  refine q11Edge082_exact q11EdgeS005G039082F00U q11EdgeS005G039082Y q11EdgeS005G039082F00LogArgument q11EdgeS005G039082F00AtanArgument q11EdgeS005G039082F00LogValue q11EdgeS005G039082F00AtanValue q11EdgeS005G039082F00
    q11EdgeS005G039082F00LogArgument_exact q11EdgeS005G039082F00AtanArgument_exact q11EdgeS005G039082F00LogValue_exact q11EdgeS005G039082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F00U = N3.frac (11627049742170775793582901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 33202592173158307014245000 ≤ (11627049742170775793582901 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G039082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082F00LogValue.lo = N3.frac (-2300364333195) (1099511627776) := by simp only [q11EdgeS005G039082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082F00LogValue.hi = N3.frac (-2300364333193) (1099511627776) := by simp only [q11EdgeS005G039082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-2300364333195 : Int) * (2199023255552 : Int) = (-2300364333195 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.lo) = N3.frac (-2300364333195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-2300364333193 : Int) * (2199023255552 : Int) = (-2300364333193 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.hi) = N3.frac (-2300364333193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082F00AtanValue.lo = N3.frac (1639069938983) (1099511627776) := by simp only [q11EdgeS005G039082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082F00AtanValue.hi = N3.frac (1639069938985) (1099511627776) := by simp only [q11EdgeS005G039082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-2300364333195 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4499387588747 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.lo) - (1 : Rat)) = N3.frac (-4499387588747) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11627049742170775793582901 : Int) * (-4499387588747 : Int) * (73013272333383934800337756739338240000 : Int) = (-52314603303667194939379324326239215047 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.lo) - (1 : Rat))) = N3.frac (-52314603303667194939379324326239215047) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (1639069938983 : Int) * (57041619010456199062763872452608 : Int) = (2389413364681049883147746015625 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082F00AtanValue.lo) = N3.frac (2389413364681049883147746015625) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-52314603303667194939379324326239215047 : Int) * 57041619010456199062763872452608 + (2389413364681049883147746015625 : Int) * 73013272333383934800337756739338240000) * (73013272333383934800337756739338240000 : Int) = (-49256154196875451088950209426239215047 : Int) * 73013272333383934800337756739338240000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F00AtanValue.lo)) = N3.frac (-49256154196875451088950209426239215047) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-2300364333193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4499387588745 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.hi) - (1 : Rat)) = N3.frac (-4499387588745) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (11627049742170775793582901 : Int) * (-4499387588745 : Int) * (14602654466676786960067551347867648000 : Int) = (-10462920660728788167978996554930409849 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.hi) - (1 : Rat))) = N3.frac (-10462920660728788167978996554930409849) (14602654466676786960067551347867648000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (1639069938985 : Int) * (57041619010456199062763872452608 : Int) = (2389413364683965455336402734375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082F00AtanValue.hi) = N3.frac (2389413364683965455336402734375) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-10462920660728788167978996554930409849 : Int) * 57041619010456199062763872452608 + (2389413364683965455336402734375 : Int) * 14602654466676786960067551347867648000) * (14602654466676786960067551347867648000 : Int) = (-9851230839369693011412877454930409849 : Int) * 14602654466676786960067551347867648000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F00AtanValue.hi)) = N3.frac (-9851230839369693011412877454930409849) (14602654466676786960067551347867648000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (73013272333383934800337756739338240000 : Nat) := by decide +kernel
  have hInt79 : (-741751637041 : Int) * 73013272333383934800337756739338240000 ≤ (-49256154196875451088950209426239215047 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-49256154196875451088950209426239215047 : Int) * 1099511627776 < ((-741751637041 : Int)+1) * 73013272333383934800337756739338240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F00AtanValue.lo))) = N3.frac (-741751637041) 1099511627776 := root129_rdn_cert (-741751637041 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14602654466676786960067551347867648000 : Nat) := by decide +kernel
  have hInt83 : ((-741751637040 : Int)-1) * 14602654466676786960067551347867648000 < (-9851230839369693011412877454930409849 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-9851230839369693011412877454930409849 : Int) * 1099511627776 ≤ (-741751637040 : Int) * 14602654466676786960067551347867648000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F00AtanValue.hi))) = N3.frac (-741751637040) 1099511627776 := root129_rup_cert (-741751637040 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082F00.g.lo = N3.frac (-741751637041) (1099511627776) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-741751637041 : Int) * 1099511627776 = (-741751637041 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F00AtanValue.lo))) = q11EdgeS005G039082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082F00.g.hi = N3.frac (-46359477315) (68719476736) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-741751637040 : Int) * 68719476736 = (-46359477315 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F00AtanValue.hi))) = q11EdgeS005G039082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082F00.l.lo = N3.frac (-2300364333195) (2199023255552) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2300364333195 : Int) * 2199023255552 = (-2300364333195 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.lo) = q11EdgeS005G039082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082F00.l.hi = N3.frac (-2300364333193) (2199023255552) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-2300364333193 : Int) * 2199023255552 = (-2300364333193 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F00LogValue.hi) = q11EdgeS005G039082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082F00.a.lo = N3.frac (1639069938983) (1099511627776) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1639069938983 : Int) * 1099511627776 = (1639069938983 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082F00AtanValue.lo = q11EdgeS005G039082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082F00.a.hi = N3.frac (1639069938985) (1099511627776) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1639069938985 : Int) * 1099511627776 = (1639069938985 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082F00AtanValue.hi = q11EdgeS005G039082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082F00_exact : edge (q11EdgeS005G039082X + frequencyEdge 0) q11EdgeS005G039082Y = q11EdgeS005G039082F00 := by
  rw [q11EdgeS005G039082F00U_exact]
  exact q11EdgeS005G039082F00AtU_exact

end Li2Lean.P0.Q11Data
end
