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

def q11EdgeS005G039082P06U : Rat := ((-38176838517566684727784599 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082P06LogArgument : Rat := ((1458341456661939519363753620968403671069854541590801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082P06AtanArgument : Rat := ((-12725612839188894909261533 : Rat) / 310994366790050000000000)
theorem q11EdgeS005G039082P06U_exact : q11EdgeS005G039082X - pinnedEdge 6 = q11EdgeS005G039082P06U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 32 - (32 : Int) * 33202592173158307014245000) * (33202592173158307014245000 : Int) = (-38176838517566684727784599 : Int) * 33202592173158307014245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X - pinnedEdge 6) = N3.frac (-38176838517566684727784599) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082P06U = N3.frac (-38176838517566684727784599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-38176838517566684727784599 : Int) * 33202592173158307014245000 = (-38176838517566684727784599 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X - pinnedEdge 6) = q11EdgeS005G039082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082P06LogArgument_exact : q11EdgeS005G039082P06U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082P06LogArgument := by
  have hBridge1 : q11EdgeS005G039082P06U = N3.frac (-38176838517566684727784599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38176838517566684727784599 : Int) * (-38176838517566684727784599 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (1457470999196363221974686609945903671069854541590801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P06U * q11EdgeS005G039082P06U) = N3.frac (1457470999196363221974686609945903671069854541590801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06U ^ 2) = (q11EdgeS005G039082P06U * q11EdgeS005G039082P06U) := pow_two q11EdgeS005G039082P06U
  have hBridge8 : (q11EdgeS005G039082P06U ^ 2) = N3.frac (1457470999196363221974686609945903671069854541590801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1457470999196363221974686609945903671069854541590801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (1458341456661939519363753620968403671069854541590801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082P06U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (1458341456661939519363753620968403671069854541590801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082P06LogArgument = N3.frac (1458341456661939519363753620968403671069854541590801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1458341456661939519363753620968403671069854541590801 : Int) * 1102412127017073268393229134119529166632920025000000 = (1458341456661939519363753620968403671069854541590801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082P06U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082P06AtanArgument_exact : q11EdgeS005G039082P06U / q11EdgeS005G039082Y = q11EdgeS005G039082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G039082P06U = N3.frac (-38176838517566684727784599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38176838517566684727784599 : Int) * 6640518434631661402849 * (310994366790050000000000 : Int) = (-12725612839188894909261533 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P06U / q11EdgeS005G039082Y) = N3.frac (-12725612839188894909261533) (310994366790050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082P06AtanArgument = N3.frac (-12725612839188894909261533) (310994366790050000000000) := by simp only [q11EdgeS005G039082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-12725612839188894909261533 : Int) * 310994366790050000000000 = (-12725612839188894909261533 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P06U / q11EdgeS005G039082Y) = q11EdgeS005G039082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082P06LogK : Int := 0
def q11EdgeS005G039082P06LogDown : Rat := ((1454504490263 : Rat) / 1099511627776)
def q11EdgeS005G039082P06LogUp : Rat := ((181813061283 : Rat) / 137438953472)
def q11EdgeS005G039082P06LogY : Rat := ((354992862487 : Rat) / 2554016118039)
theorem q11EdgeS005G039082P06LogK_exact : logRed q11EdgeS005G039082P06LogArgument = q11EdgeS005G039082P06LogK := by
  have hBridge1 : q11EdgeS005G039082P06LogArgument = N3.frac (1458341456661939519363753620968403671069854541590801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-389842510258802981494218716049802351939839283950799 : Int) * 1458341456661939519363753620968403671069854541590801 + (515708672234848345553359296783923540009131160907427 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082P06LogArgument.num = (1458341456661939519363753620968403671069854541590801 : Int) ∧ q11EdgeS005G039082P06LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (-389842510258802981494218716049802351939839283950799) (515708672234848345553359296783923540009131160907427) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 169 ≤ 1458341456661939519363753620968403671069854541590801 := by decide +kernel
  have hInt6 : (1458341456661939519363753620968403671069854541590801 : Nat) < 2 ^ (169 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1458341456661939519363753620968403671069854541590801 = 169 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 169 ≤ 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hInt9 : (1102412127017073268393229134119529166632920025000000 : Nat) < 2 ^ (169 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1102412127017073268393229134119529166632920025000000 = 169 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1458341456661939519363753620968403671069854541590801 : Int) * 1 * (1102412127017073268393229134119529166632920025000000 : Int) = (1458341456661939519363753620968403671069854541590801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P06LogArgument / pow2z (0 : Int)) = N3.frac (1458341456661939519363753620968403671069854541590801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1458341456661939519363753620968403671069854541590801 : Int) * 3 ≤ (4 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G039082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1102412127017073268393229134119529166632920025000000 ≤ (1458341456661939519363753620968403671069854541590801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (169 : Int) - 169 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1458341456661939519363753620968403671069854541590801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G039082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G039082P06LogDown_exact : rdn (q11EdgeS005G039082P06LogArgument / pow2z q11EdgeS005G039082P06LogK) = q11EdgeS005G039082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G039082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P06LogArgument = N3.frac (1458341456661939519363753620968403671069854541590801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1458341456661939519363753620968403671069854541590801 : Int) * 1 * (1102412127017073268393229134119529166632920025000000 : Int) = (1458341456661939519363753620968403671069854541590801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P06LogArgument / pow2z q11EdgeS005G039082P06LogK) = N3.frac (1458341456661939519363753620968403671069854541590801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1102412127017073268393229134119529166632920025000000 : Nat) := by decide +kernel
  have hInt17 : (1454504490263 : Int) * 1102412127017073268393229134119529166632920025000000 ≤ (1458341456661939519363753620968403671069854541590801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1458341456661939519363753620968403671069854541590801 : Int) * 1099511627776 < ((1454504490263 : Int)+1) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G039082P06LogArgument / pow2z q11EdgeS005G039082P06LogK)) = N3.frac (1454504490263) 1099511627776 := root129_rdn_cert (1454504490263 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082P06LogDown = N3.frac (1454504490263) (1099511627776) := by simp only [q11EdgeS005G039082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1454504490263 : Int) * 1099511627776 = (1454504490263 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G039082P06LogArgument / pow2z q11EdgeS005G039082P06LogK)) = q11EdgeS005G039082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082P06LogUp_exact : rup (q11EdgeS005G039082P06LogArgument / pow2z q11EdgeS005G039082P06LogK) = q11EdgeS005G039082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G039082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P06LogArgument = N3.frac (1458341456661939519363753620968403671069854541590801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1458341456661939519363753620968403671069854541590801 : Int) * 1 * (1102412127017073268393229134119529166632920025000000 : Int) = (1458341456661939519363753620968403671069854541590801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P06LogArgument / pow2z q11EdgeS005G039082P06LogK) = N3.frac (1458341456661939519363753620968403671069854541590801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1102412127017073268393229134119529166632920025000000 : Nat) := by decide +kernel
  have hInt17 : ((1454504490264 : Int)-1) * 1102412127017073268393229134119529166632920025000000 < (1458341456661939519363753620968403671069854541590801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1458341456661939519363753620968403671069854541590801 : Int) * 1099511627776 ≤ (1454504490264 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G039082P06LogArgument / pow2z q11EdgeS005G039082P06LogK)) = N3.frac (1454504490264) 1099511627776 := root129_rup_cert (1454504490264 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082P06LogUp = N3.frac (181813061283) (137438953472) := by simp only [q11EdgeS005G039082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1454504490264 : Int) * 137438953472 = (181813061283 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G039082P06LogArgument / pow2z q11EdgeS005G039082P06LogK)) = q11EdgeS005G039082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082P06LogY_exact : logCoordinate q11EdgeS005G039082P06LogDown = q11EdgeS005G039082P06LogY := by
  have hBridge1 : q11EdgeS005G039082P06LogDown = N3.frac (1454504490263) (1099511627776) := by simp only [q11EdgeS005G039082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1454504490263 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (354992862487 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082P06LogDown - (1 : Rat)) = N3.frac (354992862487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1454504490263 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2554016118039 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P06LogDown + (1 : Rat)) = N3.frac (2554016118039) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (354992862487 : Int) * 1099511627776 * (2554016118039 : Int) = (354992862487 : Int) * 1099511627776 * (2554016118039 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082P06LogDown - (1 : Rat)) / (q11EdgeS005G039082P06LogDown + (1 : Rat))) = N3.frac (354992862487) (2554016118039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082P06LogDown = ((q11EdgeS005G039082P06LogDown - (1 : Rat)) / (q11EdgeS005G039082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082P06LogDown = N3.frac (354992862487) (2554016118039) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (354992862487 : Int) * 2554016118039 = (354992862487 : Int) * 2554016118039 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082P06LogDown = q11EdgeS005G039082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082P06LogH0 : Rat := ((4576331962953522337486141336985062025338397654799313988602958235987556853983475463417841743185651050529875360227439554222537932 : Rat) / 4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385)
def q11EdgeS005G039082P06LogH1 : Rat := ((235073391260329046617843115108021845317528678688580151392595057862637246681558228670400550223264601163 : Rat) / 697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185)
def q11EdgeS005G039082P06LogH2 : Rat := ((21670794286445595297624570443789355964669648806857236863364423326986302117472 : Rat) / 106856890389278207492283810152798556863234559929875470991985685348917019767985)
def q11EdgeS005G039082P06LogH3 : Rat := ((475188651268062520258811661689305230572935482397975 : Rat) / 3276312056623541657677634016303385696781646747870957)
def q11EdgeS005G039082P06LogH4 : Rat := ((8098573448331495757743028 : Rat) / 71752981643233034993260731)
def q11EdgeS005G039082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P06LogP1 : Rat := ((126019932416714091825169 : Rat) / 6522998331203003181205521)
def q11EdgeS005G039082P06LogP2 : Rat := ((15881023366313187204149740862691381193661878561 : Rat) / 42549507228877164385423818393550463594566840881441)
def q11EdgeS005G039082P06LogP3 : Rat := ((2001325491331045171517708458581366258554381012826966866092281721301809 : Rat) / 277550364647475863616321584812463784060349506311364859719443338568615635761)
def q11EdgeS005G039082P06LogP4 : Rat := ((252206903161385436570166579831336776226958674569232764264111312107476243191688689775511430721 : Rat) / 1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481)
def q11EdgeS005G039082P06LogP5 : Rat := ((31783096891426548345297782194770015351382773269156672314841248055570593061368795936812600997708935338379981387616849 : Rat) / 11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601)
def q11EdgeS005G039082P06LogP6 : Rat := ((4005303722251449361971305097715600993370810730434238295863469346758816988941222481545335994904396623624731469418016773807612748957666672481 : Rat) / 77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121)
theorem q11EdgeS005G039082P06LogH6_exact : hsum (q11EdgeS005G039082P06LogY ^ 2) 6 0 = q11EdgeS005G039082P06LogH6 := by
  have hBridge1 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge8 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082P06LogH5_exact : hsum (q11EdgeS005G039082P06LogY ^ 2) 5 1 = q11EdgeS005G039082P06LogH5 := by
  have hBridge1 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge8 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126019932416714091825169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6522998331203003181205521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH6)) = q11EdgeS005G039082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 5 0 q11EdgeS005G039082P06LogH6 q11EdgeS005G039082P06LogH5 q11EdgeS005G039082P06LogH6_exact hBridge32
theorem q11EdgeS005G039082P06LogH4_exact : hsum (q11EdgeS005G039082P06LogY ^ 2) 4 2 = q11EdgeS005G039082P06LogH4 := by
  have hBridge1 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge8 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P06LogH4 = N3.frac (8098573448331495757743028) (71752981643233034993260731) := by simp only [q11EdgeS005G039082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71752981643233034993260731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126019932416714091825169 : Int) * (1 : Int) * (71752981643233034993260731 : Int) = (126019932416714091825169 : Int) * 6522998331203003181205521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH5) = N3.frac (126019932416714091825169) (71752981643233034993260731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71752981643233034993260731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (71752981643233034993260731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71752981643233034993260731 + (126019932416714091825169 : Int) * 9) * (71752981643233034993260731 : Int) = (8098573448331495757743028 : Int) * 9 * 71752981643233034993260731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH5)) = N3.frac (8098573448331495757743028) (71752981643233034993260731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71752981643233034993260731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (71752981643233034993260731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8098573448331495757743028 : Int) * 71752981643233034993260731 = (8098573448331495757743028 : Int) * 71752981643233034993260731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH5)) = q11EdgeS005G039082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 4 1 q11EdgeS005G039082P06LogH5 q11EdgeS005G039082P06LogH4 q11EdgeS005G039082P06LogH5_exact hBridge32
theorem q11EdgeS005G039082P06LogH3_exact : hsum (q11EdgeS005G039082P06LogY ^ 2) 3 3 = q11EdgeS005G039082P06LogH3 := by
  have hBridge1 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge8 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P06LogH3 = N3.frac (475188651268062520258811661689305230572935482397975) (3276312056623541657677634016303385696781646747870957) := by simp only [q11EdgeS005G039082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P06LogH4 = N3.frac (8098573448331495757743028) (71752981643233034993260731) := by simp only [q11EdgeS005G039082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (71752981643233034993260731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (468044579517648808239662002329055099540235249695851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126019932416714091825169 : Int) * (8098573448331495757743028 : Int) * (468044579517648808239662002329055099540235249695851 : Int) = (1020581678630530288449951337178590147528604671732 : Int) * 6522998331203003181205521 * 71752981643233034993260731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH4) = N3.frac (1020581678630530288449951337178590147528604671732) (468044579517648808239662002329055099540235249695851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (468044579517648808239662002329055099540235249695851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3276312056623541657677634016303385696781646747870957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 468044579517648808239662002329055099540235249695851 + (1020581678630530288449951337178590147528604671732 : Int) * 7) * (3276312056623541657677634016303385696781646747870957 : Int) = (475188651268062520258811661689305230572935482397975 : Int) * 7 * 468044579517648808239662002329055099540235249695851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH4)) = N3.frac (475188651268062520258811661689305230572935482397975) (3276312056623541657677634016303385696781646747870957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3276312056623541657677634016303385696781646747870957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3276312056623541657677634016303385696781646747870957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (475188651268062520258811661689305230572935482397975 : Int) * 3276312056623541657677634016303385696781646747870957 = (475188651268062520258811661689305230572935482397975 : Int) * 3276312056623541657677634016303385696781646747870957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH4)) = q11EdgeS005G039082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 3 2 q11EdgeS005G039082P06LogH4 q11EdgeS005G039082P06LogH3 q11EdgeS005G039082P06LogH4_exact hBridge32
theorem q11EdgeS005G039082P06LogH2_exact : hsum (q11EdgeS005G039082P06LogY ^ 2) 2 4 = q11EdgeS005G039082P06LogH2 := by
  have hBridge1 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge8 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P06LogH2 = N3.frac (21670794286445595297624570443789355964669648806857236863364423326986302117472) (106856890389278207492283810152798556863234559929875470991985685348917019767985) := by simp only [q11EdgeS005G039082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P06LogH3 = N3.frac (475188651268062520258811661689305230572935482397975) (3276312056623541657677634016303385696781646747870957) := by simp only [q11EdgeS005G039082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3276312056623541657677634016303385696781646747870957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21371378077855641498456762030559711372646911985975094198397137069783403953597 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126019932416714091825169 : Int) * (475188651268062520258811661689305230572935482397975 : Int) * (21371378077855641498456762030559711372646911985975094198397137069783403953597 : Int) = (59883241717990759833561682645928918404547364176428532993457251440579632775 : Int) * 6522998331203003181205521 * 3276312056623541657677634016303385696781646747870957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH3) = N3.frac (59883241717990759833561682645928918404547364176428532993457251440579632775) (21371378077855641498456762030559711372646911985975094198397137069783403953597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21371378077855641498456762030559711372646911985975094198397137069783403953597 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (106856890389278207492283810152798556863234559929875470991985685348917019767985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21371378077855641498456762030559711372646911985975094198397137069783403953597 + (59883241717990759833561682645928918404547364176428532993457251440579632775 : Int) * 5) * (106856890389278207492283810152798556863234559929875470991985685348917019767985 : Int) = (21670794286445595297624570443789355964669648806857236863364423326986302117472 : Int) * 5 * 21371378077855641498456762030559711372646911985975094198397137069783403953597 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH3)) = N3.frac (21670794286445595297624570443789355964669648806857236863364423326986302117472) (106856890389278207492283810152798556863234559929875470991985685348917019767985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106856890389278207492283810152798556863234559929875470991985685348917019767985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (106856890389278207492283810152798556863234559929875470991985685348917019767985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21670794286445595297624570443789355964669648806857236863364423326986302117472 : Int) * 106856890389278207492283810152798556863234559929875470991985685348917019767985 = (21670794286445595297624570443789355964669648806857236863364423326986302117472 : Int) * 106856890389278207492283810152798556863234559929875470991985685348917019767985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH3)) = q11EdgeS005G039082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 2 3 q11EdgeS005G039082P06LogH3 q11EdgeS005G039082P06LogH2 q11EdgeS005G039082P06LogH3_exact hBridge32
theorem q11EdgeS005G039082P06LogH1_exact : hsum (q11EdgeS005G039082P06LogY ^ 2) 1 5 = q11EdgeS005G039082P06LogH1 := by
  have hBridge1 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge8 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P06LogH1 = N3.frac (235073391260329046617843115108021845317528678688580151392595057862637246681558228670400550223264601163) (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185) := by simp only [q11EdgeS005G039082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P06LogH2 = N3.frac (21670794286445595297624570443789355964669648806857236863364423326986302117472) (106856890389278207492283810152798556863234559929875470991985685348917019767985) := by simp only [q11EdgeS005G039082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106856890389278207492283810152798556863234559929875470991985685348917019767985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126019932416714091825169 : Int) * (21670794286445595297624570443789355964669648806857236863364423326986302117472 : Int) * (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 : Int) = (2730952031394387801312405644811067218886180779927990013078315381480203711525127940543679629924252768 : Int) * 6522998331203003181205521 * 106856890389278207492283810152798556863234559929875470991985685348917019767985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH2) = N3.frac (2730952031394387801312405644811067218886180779927990013078315381480203711525127940543679629924252768) (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 + (2730952031394387801312405644811067218886180779927990013078315381480203711525127940543679629924252768 : Int) * 3) * (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 : Int) = (235073391260329046617843115108021845317528678688580151392595057862637246681558228670400550223264601163 : Int) * 3 * 697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH2)) = N3.frac (235073391260329046617843115108021845317528678688580151392595057862637246681558228670400550223264601163) (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (235073391260329046617843115108021845317528678688580151392595057862637246681558228670400550223264601163 : Int) * 697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 = (235073391260329046617843115108021845317528678688580151392595057862637246681558228670400550223264601163 : Int) * 697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH2)) = q11EdgeS005G039082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 1 4 q11EdgeS005G039082P06LogH2 q11EdgeS005G039082P06LogH1 q11EdgeS005G039082P06LogH2_exact hBridge32
theorem q11EdgeS005G039082P06LogH0_exact : hsum (q11EdgeS005G039082P06LogY ^ 2) 0 6 = q11EdgeS005G039082P06LogH0 := by
  have hBridge1 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge8 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P06LogH0 = N3.frac (4576331962953522337486141336985062025338397654799313988602958235987556853983475463417841743185651050529875360227439554222537932) (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385) := by simp only [q11EdgeS005G039082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P06LogH1 = N3.frac (235073391260329046617843115108021845317528678688580151392595057862637246681558228670400550223264601163) (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185) := by simp only [q11EdgeS005G039082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126019932416714091825169 : Int) * (235073391260329046617843115108021845317528678688580151392595057862637246681558228670400550223264601163 : Int) * (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 : Int) = (29623932879594455503716057567726662762876158026592567640007106628370239780274748046187145682829215742481687869298115510071547 : Int) * 6522998331203003181205521 * 697027317686803976449592128389632334295927493725956484138550227443471128910099302189570611780021045185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH1) = N3.frac (29623932879594455503716057567726662762876158026592567640007106628370239780274748046187145682829215742481687869298115510071547) (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 + (29623932879594455503716057567726662762876158026592567640007106628370239780274748046187145682829215742481687869298115510071547 : Int) * 1) * (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 : Int) = (4576331962953522337486141336985062025338397654799313988602958235987556853983475463417841743185651050529875360227439554222537932 : Int) * 1 * 4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH1)) = N3.frac (4576331962953522337486141336985062025338397654799313988602958235987556853983475463417841743185651050529875360227439554222537932) (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4576331962953522337486141336985062025338397654799313988602958235987556853983475463417841743185651050529875360227439554222537932 : Int) * 4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 = (4576331962953522337486141336985062025338397654799313988602958235987556853983475463417841743185651050529875360227439554222537932 : Int) * 4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P06LogY ^ 2) * q11EdgeS005G039082P06LogH1)) = q11EdgeS005G039082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 0 5 q11EdgeS005G039082P06LogH1 q11EdgeS005G039082P06LogH0 q11EdgeS005G039082P06LogH1_exact hBridge32
theorem q11EdgeS005G039082P06LogP0_exact : (q11EdgeS005G039082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P06LogP0 := by
  have hBridge1 : q11EdgeS005G039082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082P06LogP1_exact : (q11EdgeS005G039082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P06LogP1 := by
  have hBridge1 : q11EdgeS005G039082P06LogP1 = N3.frac (126019932416714091825169) (6522998331203003181205521) := by simp only [q11EdgeS005G039082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge10 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (126019932416714091825169 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 1 * 6522998331203003181205521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P06LogP0 * (q11EdgeS005G039082P06LogY ^ 2)) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (126019932416714091825169 : Int) * 6522998331203003181205521 = (126019932416714091825169 : Int) * 6522998331203003181205521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P06LogP0 * (q11EdgeS005G039082P06LogY ^ 2)) = q11EdgeS005G039082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 0 q11EdgeS005G039082P06LogP0 q11EdgeS005G039082P06LogP1 q11EdgeS005G039082P06LogP0_exact hBridge19
theorem q11EdgeS005G039082P06LogP2_exact : (q11EdgeS005G039082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P06LogP2 := by
  have hBridge1 : q11EdgeS005G039082P06LogP2 = N3.frac (15881023366313187204149740862691381193661878561) (42549507228877164385423818393550463594566840881441) := by simp only [q11EdgeS005G039082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P06LogP1 = N3.frac (126019932416714091825169) (6522998331203003181205521) := by simp only [q11EdgeS005G039082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge10 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge9.trans hBridge8
  have hInt11 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42549507228877164385423818393550463594566840881441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (126019932416714091825169 : Int) * (126019932416714091825169 : Int) * (42549507228877164385423818393550463594566840881441 : Int) = (15881023366313187204149740862691381193661878561 : Int) * 6522998331203003181205521 * 6522998331203003181205521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P06LogP1 * (q11EdgeS005G039082P06LogY ^ 2)) = N3.frac (15881023366313187204149740862691381193661878561) (42549507228877164385423818393550463594566840881441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42549507228877164385423818393550463594566840881441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42549507228877164385423818393550463594566840881441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15881023366313187204149740862691381193661878561 : Int) * 42549507228877164385423818393550463594566840881441 = (15881023366313187204149740862691381193661878561 : Int) * 42549507228877164385423818393550463594566840881441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P06LogP1 * (q11EdgeS005G039082P06LogY ^ 2)) = q11EdgeS005G039082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 1 q11EdgeS005G039082P06LogP1 q11EdgeS005G039082P06LogP2 q11EdgeS005G039082P06LogP1_exact hBridge19
theorem q11EdgeS005G039082P06LogP3_exact : (q11EdgeS005G039082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P06LogP3 := by
  have hBridge1 : q11EdgeS005G039082P06LogP3 = N3.frac (2001325491331045171517708458581366258554381012826966866092281721301809) (277550364647475863616321584812463784060349506311364859719443338568615635761) := by simp only [q11EdgeS005G039082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P06LogP2 = N3.frac (15881023366313187204149740862691381193661878561) (42549507228877164385423818393550463594566840881441) := by simp only [q11EdgeS005G039082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge10 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge9.trans hBridge8
  have hInt11 : (42549507228877164385423818393550463594566840881441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (277550364647475863616321584812463784060349506311364859719443338568615635761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15881023366313187204149740862691381193661878561 : Int) * (126019932416714091825169 : Int) * (277550364647475863616321584812463784060349506311364859719443338568615635761 : Int) = (2001325491331045171517708458581366258554381012826966866092281721301809 : Int) * 42549507228877164385423818393550463594566840881441 * 6522998331203003181205521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P06LogP2 * (q11EdgeS005G039082P06LogY ^ 2)) = N3.frac (2001325491331045171517708458581366258554381012826966866092281721301809) (277550364647475863616321584812463784060349506311364859719443338568615635761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (277550364647475863616321584812463784060349506311364859719443338568615635761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (277550364647475863616321584812463784060349506311364859719443338568615635761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2001325491331045171517708458581366258554381012826966866092281721301809 : Int) * 277550364647475863616321584812463784060349506311364859719443338568615635761 = (2001325491331045171517708458581366258554381012826966866092281721301809 : Int) * 277550364647475863616321584812463784060349506311364859719443338568615635761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P06LogP2 * (q11EdgeS005G039082P06LogY ^ 2)) = q11EdgeS005G039082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 2 q11EdgeS005G039082P06LogP2 q11EdgeS005G039082P06LogP3 q11EdgeS005G039082P06LogP2_exact hBridge19
theorem q11EdgeS005G039082P06LogP4_exact : (q11EdgeS005G039082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P06LogP4 := by
  have hBridge1 : q11EdgeS005G039082P06LogP4 = N3.frac (252206903161385436570166579831336776226958674569232764264111312107476243191688689775511430721) (1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481) := by simp only [q11EdgeS005G039082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P06LogP3 = N3.frac (2001325491331045171517708458581366258554381012826966866092281721301809) (277550364647475863616321584812463784060349506311364859719443338568615635761) := by simp only [q11EdgeS005G039082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge10 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge9.trans hBridge8
  have hInt11 : (277550364647475863616321584812463784060349506311364859719443338568615635761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2001325491331045171517708458581366258554381012826966866092281721301809 : Int) * (126019932416714091825169 : Int) * (1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481 : Int) = (252206903161385436570166579831336776226958674569232764264111312107476243191688689775511430721 : Int) * 277550364647475863616321584812463784060349506311364859719443338568615635761 * 6522998331203003181205521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P06LogP3 * (q11EdgeS005G039082P06LogY ^ 2)) = N3.frac (252206903161385436570166579831336776226958674569232764264111312107476243191688689775511430721) (1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (252206903161385436570166579831336776226958674569232764264111312107476243191688689775511430721 : Int) * 1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481 = (252206903161385436570166579831336776226958674569232764264111312107476243191688689775511430721 : Int) * 1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P06LogP3 * (q11EdgeS005G039082P06LogY ^ 2)) = q11EdgeS005G039082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 3 q11EdgeS005G039082P06LogP3 q11EdgeS005G039082P06LogP4 q11EdgeS005G039082P06LogP3_exact hBridge19
theorem q11EdgeS005G039082P06LogP5_exact : (q11EdgeS005G039082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P06LogP5 := by
  have hBridge1 : q11EdgeS005G039082P06LogP5 = N3.frac (31783096891426548345297782194770015351382773269156672314841248055570593061368795936812600997708935338379981387616849) (11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601) := by simp only [q11EdgeS005G039082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P06LogP4 = N3.frac (252206903161385436570166579831336776226958674569232764264111312107476243191688689775511430721) (1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481) := by simp only [q11EdgeS005G039082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge10 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge9.trans hBridge8
  have hInt11 : (1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (252206903161385436570166579831336776226958674569232764264111312107476243191688689775511430721 : Int) * (126019932416714091825169 : Int) * (11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601 : Int) = (31783096891426548345297782194770015351382773269156672314841248055570593061368795936812600997708935338379981387616849 : Int) * 1810460565420270068700239294518525543625785697989497361398831759593431503662595590102780809818236481 * 6522998331203003181205521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P06LogP4 * (q11EdgeS005G039082P06LogY ^ 2)) = N3.frac (31783096891426548345297782194770015351382773269156672314841248055570593061368795936812600997708935338379981387616849) (11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31783096891426548345297782194770015351382773269156672314841248055570593061368795936812600997708935338379981387616849 : Int) * 11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601 = (31783096891426548345297782194770015351382773269156672314841248055570593061368795936812600997708935338379981387616849 : Int) * 11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P06LogP4 * (q11EdgeS005G039082P06LogY ^ 2)) = q11EdgeS005G039082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 4 q11EdgeS005G039082P06LogP4 q11EdgeS005G039082P06LogP5 q11EdgeS005G039082P06LogP4_exact hBridge19
theorem q11EdgeS005G039082P06LogP6_exact : (q11EdgeS005G039082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P06LogP6 := by
  have hBridge1 : q11EdgeS005G039082P06LogP6 = N3.frac (4005303722251449361971305097715600993370810730434238295863469346758816988941222481545335994904396623624731469418016773807612748957666672481) (77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121) := by simp only [q11EdgeS005G039082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P06LogP5 = N3.frac (31783096891426548345297782194770015351382773269156672314841248055570593061368795936812600997708935338379981387616849) (11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601) := by simp only [q11EdgeS005G039082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge10 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge9.trans hBridge8
  have hInt11 : (11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31783096891426548345297782194770015351382773269156672314841248055570593061368795936812600997708935338379981387616849 : Int) * (126019932416714091825169 : Int) * (77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121 : Int) = (4005303722251449361971305097715600993370810730434238295863469346758816988941222481545335994904396623624731469418016773807612748957666672481 : Int) * 11809631246945267225928377349135936006689666225383692002501171764569315881047274585380921032474861908538684863267899840811601 * 6522998331203003181205521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P06LogP5 * (q11EdgeS005G039082P06LogY ^ 2)) = N3.frac (4005303722251449361971305097715600993370810730434238295863469346758816988941222481545335994904396623624731469418016773807612748957666672481) (77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4005303722251449361971305097715600993370810730434238295863469346758816988941222481545335994904396623624731469418016773807612748957666672481 : Int) * 77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121 = (4005303722251449361971305097715600993370810730434238295863469346758816988941222481545335994904396623624731469418016773807612748957666672481 : Int) * 77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P06LogP5 * (q11EdgeS005G039082P06LogY ^ 2)) = q11EdgeS005G039082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06LogY ^ 2) 5 q11EdgeS005G039082P06LogP5 q11EdgeS005G039082P06LogP6 q11EdgeS005G039082P06LogP5_exact hBridge19
def q11EdgeS005G039082P06LogPositive : QI := ⟨((307642451429 : Rat) / 1099511627776), ((307642451463 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P06LogPositive_exact : logPos q11EdgeS005G039082P06LogArgument q11EdgeS005G039082P06LogK = q11EdgeS005G039082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082P06LogArgument q11EdgeS005G039082P06LogK q11EdgeS005G039082P06LogDown q11EdgeS005G039082P06LogUp q11EdgeS005G039082P06LogY q11EdgeS005G039082P06LogH0 q11EdgeS005G039082P06LogP6 q11EdgeS005G039082P06LogPositive
    q11EdgeS005G039082P06LogDown_exact q11EdgeS005G039082P06LogUp_exact q11EdgeS005G039082P06LogY_exact q11EdgeS005G039082P06LogH0_exact q11EdgeS005G039082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P06LogDown = N3.frac (1454504490263) (1099511627776) := by simp only [q11EdgeS005G039082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P06LogUp = N3.frac (181813061283) (137438953472) := by simp only [q11EdgeS005G039082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P06LogY = N3.frac (354992862487) (2554016118039) := by simp only [q11EdgeS005G039082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082P06LogH0 = N3.frac (4576331962953522337486141336985062025338397654799313988602958235987556853983475463417841743185651050529875360227439554222537932) (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385) := by simp only [q11EdgeS005G039082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082P06LogP6 = N3.frac (4005303722251449361971305097715600993370810730434238295863469346758816988941222481545335994904396623624731469418016773807612748957666672481) (77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121) := by simp only [q11EdgeS005G039082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1454504490263 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2554016118039 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2554016118039 ≤ (354992862487 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G039082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (354992862487 : Int) * (4576331962953522337486141336985062025338397654799313988602958235987556853983475463417841743185651050529875360227439554222537932 : Int) * (11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015 : Int) = (1624565183219622533523500576908584450734119508311096166338065438309334864909250243355428492961032192692319132238469038716225988290617356884 : Int) * 2554016118039 * 4546708030073927881982425279417335362575521496772721420962951129359186614203200715371654597502821834787393672358141438712466385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogH0) = N3.frac (1624565183219622533523500576908584450734119508311096166338065438309334864909250243355428492961032192692319132238469038716225988290617356884) (11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1624565183219622533523500576908584450734119508311096166338065438309334864909250243355428492961032192692319132238469038716225988290617356884 : Int) * (11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015 : Int) = (3249130366439245067047001153817168901468239016622192332676130876618669729818500486710856985922064385384638264476938077432451976581234713768 : Int) * 1 * 11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogH0)) = N3.frac (3249130366439245067047001153817168901468239016622192332676130876618669729818500486710856985922064385384638264476938077432451976581234713768) (11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (196746600995647346672699980942536679781157959165357148548297678711162830861313035900640989262444723399388482016381324185856117465314579356808708808629584392193719 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (354992862487 : Int) * (4005303722251449361971305097715600993370810730434238295863469346758816988941222481545335994904396623624731469418016773807612748957666672481 : Int) * (196746600995647346672699980942536679781157959165357148548297678711162830861313035900640989262444723399388482016381324185856117465314579356808708808629584392193719 : Int) = (1421854233491878005390723397793276441274244812228745581160049794740692438510010792116896356095307803322121394015411474504545255984477017648430500120247 : Int) * 2554016118039 * 77034204915946819675073818377213859409342466275067098994545210560169052014364164193610929615477821015217589553515824050593951783095761667886222049121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) = N3.frac (1421854233491878005390723397793276441274244812228745581160049794740692438510010792116896356095307803322121394015411474504545255984477017648430500120247) (196746600995647346672699980942536679781157959165357148548297678711162830861313035900640989262444723399388482016381324185856117465314579356808708808629584392193719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2554016118039 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (354992862487 : Int) * (354992862487 : Int) * (6522998331203003181205521 : Int) = (126019932416714091825169 : Int) * 2554016118039 * 2554016118039 := by decide +kernel
  have hBridge36 : (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) = N3.frac (126019932416714091825169) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G039082P06LogY ^ 2) = (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogY) := pow_two q11EdgeS005G039082P06LogY
  have hBridge38 : (q11EdgeS005G039082P06LogY ^ 2) = N3.frac (126019932416714091825169) (6522998331203003181205521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6522998331203003181205521 - (126019932416714091825169 : Int) * 1) * (6522998331203003181205521 : Int) = (6396978398786289089380352 : Int) * 1 * 6522998331203003181205521 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2)) = N3.frac (6396978398786289089380352) (6522998331203003181205521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (196746600995647346672699980942536679781157959165357148548297678711162830861313035900640989262444723399388482016381324185856117465314579356808708808629584392193719 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6522998331203003181205521 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (192945589236670388167267513853191867148632824002956072919746508568761069168509462740842330960507044310737218065676731059630255151066453829507439256072446990614528 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6396978398786289089380352 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1421854233491878005390723397793276441274244812228745581160049794740692438510010792116896356095307803322121394015411474504545255984477017648430500120247 : Int) * 6522998331203003181205521 * (192945589236670388167267513853191867148632824002956072919746508568761069168509462740842330960507044310737218065676731059630255151066453829507439256072446990614528 : Int) = (1421854233491878005390723397793276441274244812228745581160049794740692438510010792116896356095307803322121394015411474504545255984477017648430500120247 : Int) * 196746600995647346672699980942536679781157959165357148548297678711162830861313035900640989262444723399388482016381324185856117465314579356808708808629584392193719 * (6396978398786289089380352 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) / ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2))) = N3.frac (1421854233491878005390723397793276441274244812228745581160049794740692438510010792116896356095307803322121394015411474504545255984477017648430500120247) (192945589236670388167267513853191867148632824002956072919746508568761069168509462740842330960507044310737218065676731059630255151066453829507439256072446990614528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (192945589236670388167267513853191867148632824002956072919746508568761069168509462740842330960507044310737218065676731059630255151066453829507439256072446990614528 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (96472794618335194083633756926595933574316412001478036459873254284380534584254731370421165480253522155368609032838365529815127575533226914753719628036223495307264 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1421854233491878005390723397793276441274244812228745581160049794740692438510010792116896356095307803322121394015411474504545255984477017648430500120247 : Int) * (96472794618335194083633756926595933574316412001478036459873254284380534584254731370421165480253522155368609032838365529815127575533226914753719628036223495307264 : Int) = (1421854233491878005390723397793276441274244812228745581160049794740692438510010792116896356095307803322121394015411474504545255984477017648430500120247 : Int) * 1 * 192945589236670388167267513853191867148632824002956072919746508568761069168509462740842330960507044310737218065676731059630255151066453829507439256072446990614528 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) / ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2)))) = N3.frac (1421854233491878005390723397793276441274244812228745581160049794740692438510010792116896356095307803322121394015411474504545255984477017648430500120247) (96472794618335194083633756926595933574316412001478036459873254284380534584254731370421165480253522155368609032838365529815127575533226914753719628036223495307264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G039082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G039082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G039082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((181813061283 : Int) * 1099511627776 - (1454504490263 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G039082P06LogUp - q11EdgeS005G039082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1454504490263 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1454504490263 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1454504490263 : Int) = (1 : Int) * 1099511627776 * (1454504490263 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G039082P06LogUp - q11EdgeS005G039082P06LogDown) / q11EdgeS005G039082P06LogDown) = N3.frac (1) (1454504490263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (96472794618335194083633756926595933574316412001478036459873254284380534584254731370421165480253522155368609032838365529815127575533226914753719628036223495307264 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3249130366439245067047001153817168901468239016622192332676130876618669729818500486710856985922064385384638264476938077432451976581234713768 : Int) * 96472794618335194083633756926595933574316412001478036459873254284380534584254731370421165480253522155368609032838365529815127575533226914753719628036223495307264 - (1421854233491878005390723397793276441274244812228745581160049794740692438510010792116896356095307803322121394015411474504545255984477017648430500120247 : Int) * 11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015) * (1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080 : Int) = (314918435876630346524917354215919361894957639448530591196055632778033017883854664394297864442404370207101281776333505239501672705729802793385730785684102698643881 : Int) * 11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015 * 96472794618335194083633756926595933574316412001478036459873254284380534584254731370421165480253522155368609032838365529815127575533226914753719628036223495307264 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) / ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2))))) = N3.frac (314918435876630346524917354215919361894957639448530591196055632778033017883854664394297864442404370207101281776333505239501672705729802793385730785684102698643881) (1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G039082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((314918435876630346524917354215919361894957639448530591196055632778033017883854664394297864442404370207101281776333505239501672705729802793385730785684102698643881 : Int) * 1 + (0 : Int) * 1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080) * (1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080 : Int) = (314918435876630346524917354215919361894957639448530591196055632778033017883854664394297864442404370207101281776333505239501672705729802793385730785684102698643881 : Int) * 1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) / ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2))))) + ((q11EdgeS005G039082P06LogK : Rat) * L2.lo)) = N3.frac (314918435876630346524917354215919361894957639448530591196055632778033017883854664394297864442404370207101281776333505239501672705729802793385730785684102698643881) (1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (96472794618335194083633756926595933574316412001478036459873254284380534584254731370421165480253522155368609032838365529815127575533226914753719628036223495307264 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3249130366439245067047001153817168901468239016622192332676130876618669729818500486710856985922064385384638264476938077432451976581234713768 : Int) * 96472794618335194083633756926595933574316412001478036459873254284380534584254731370421165480253522155368609032838365529815127575533226914753719628036223495307264 + (1421854233491878005390723397793276441274244812228745581160049794740692438510010792116896356095307803322121394015411474504545255984477017648430500120247 : Int) * 11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015) * (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 : Int) = (944755307729420835919183523025108723530402269234788910444179089015302539283412463878594348775395855547975391561549013299583821332507576299070583592442443104348933 : Int) * 11612365592826162155325599143759842750526531974153460830237376400647220718089830632202261030250504045831946593970612656217315830932979619015 * 96472794618335194083633756926595933574316412001478036459873254284380534584254731370421165480253522155368609032838365529815127575533226914753719628036223495307264 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) / ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2))))) = N3.frac (944755307729420835919183523025108723530402269234788910444179089015302539283412463878594348775395855547975391561549013299583821332507576299070583592442443104348933) (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1454504490263 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((944755307729420835919183523025108723530402269234788910444179089015302539283412463878594348775395855547975391561549013299583821332507576299070583592442443104348933 : Int) * 1454504490263 + (1 : Int) * 3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240) * (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 : Int) = (944755307731742277918328670075945264996190970423053132308175013102044021851912688167990221736814920127800552012544860082798244472279483211082695307654264008305413 : Int) * 3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 * 1454504490263 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) / ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2))))) + ((q11EdgeS005G039082P06LogUp - q11EdgeS005G039082P06LogDown) / q11EdgeS005G039082P06LogDown)) = N3.frac (944755307731742277918328670075945264996190970423053132308175013102044021851912688167990221736814920127800552012544860082798244472279483211082695307654264008305413) (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G039082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((944755307731742277918328670075945264996190970423053132308175013102044021851912688167990221736814920127800552012544860082798244472279483211082695307654264008305413 : Int) * 1 + (0 : Int) * 3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240) * (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 : Int) = (944755307731742277918328670075945264996190970423053132308175013102044021851912688167990221736814920127800552012544860082798244472279483211082695307654264008305413 : Int) * 3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) / ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2))))) + ((q11EdgeS005G039082P06LogUp - q11EdgeS005G039082P06LogDown) / q11EdgeS005G039082P06LogDown)) + ((q11EdgeS005G039082P06LogK : Rat) * L2.hi)) = N3.frac (944755307731742277918328670075945264996190970423053132308175013102044021851912688167990221736814920127800552012544860082798244472279483211082695307654264008305413) (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080 : Nat) := by decide +kernel
  have hInt113 : (307642451429 : Int) * 1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080 ≤ (314918435876630346524917354215919361894957639448530591196055632778033017883854664394297864442404370207101281776333505239501672705729802793385730785684102698643881 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (314918435876630346524917354215919361894957639448530591196055632778033017883854664394297864442404370207101281776333505239501672705729802793385730785684102698643881 : Int) * 1099511627776 < ((307642451429 : Int)+1) * 1125515937213910597642393830810285891700358140017243758698521299984439570149638532654913597269624425145967105383114264514509821714554314005460062327089274111918080 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) / ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2))))) + ((q11EdgeS005G039082P06LogK : Rat) * L2.lo))) = N3.frac (307642451429) 1099511627776 := root129_rdn_cert (307642451429 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 : Nat) := by decide +kernel
  have hInt117 : ((307642451463 : Int)-1) * 3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 < (944755307731742277918328670075945264996190970423053132308175013102044021851912688167990221736814920127800552012544860082798244472279483211082695307654264008305413 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (944755307731742277918328670075945264996190970423053132308175013102044021851912688167990221736814920127800552012544860082798244472279483211082695307654264008305413 : Int) * 1099511627776 ≤ (307642451463 : Int) * 3376547811641731792927181492430857675101074420051731276095563899953318710448915597964740791808873275437901316149342793543529465143662942016380186981267822335754240 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) / ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2))))) + ((q11EdgeS005G039082P06LogUp - q11EdgeS005G039082P06LogDown) / q11EdgeS005G039082P06LogDown)) + ((q11EdgeS005G039082P06LogK : Rat) * L2.hi))) = N3.frac (307642451463) 1099511627776 := root129_rup_cert (307642451463 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G039082P06LogPositive.lo = N3.frac (307642451429) (1099511627776) := by simp only [q11EdgeS005G039082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G039082P06LogPositive.hi = N3.frac (307642451463) (1099511627776) := by simp only [q11EdgeS005G039082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (307642451429 : Int) * 1099511627776 = (307642451429 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) / ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2))))) + ((q11EdgeS005G039082P06LogK : Rat) * L2.lo))) = q11EdgeS005G039082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (307642451463 : Int) * 1099511627776 = (307642451463 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P06LogY * q11EdgeS005G039082P06LogP6) / ((1 : Rat) - (q11EdgeS005G039082P06LogY ^ 2))))) + ((q11EdgeS005G039082P06LogUp - q11EdgeS005G039082P06LogDown) / q11EdgeS005G039082P06LogDown)) + ((q11EdgeS005G039082P06LogK : Rat) * L2.hi))) = q11EdgeS005G039082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G039082P06LogValue : QI := ⟨((307642451429 : Rat) / 1099511627776), ((307642451463 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P06LogValue_exact : logI q11EdgeS005G039082P06LogArgument = q11EdgeS005G039082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082P06LogArgument q11EdgeS005G039082P06LogK q11EdgeS005G039082P06LogPositive q11EdgeS005G039082P06LogValue q11EdgeS005G039082P06LogK_exact q11EdgeS005G039082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P06LogArgument = N3.frac (1458341456661939519363753620968403671069854541590801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (1458341456661939519363753620968403671069854541590801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P06LogPositive.lo = N3.frac (307642451429) (1099511627776) := by simp only [q11EdgeS005G039082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082P06LogPositive.hi = N3.frac (307642451463) (1099511627776) := by simp only [q11EdgeS005G039082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082P06LogValue.lo = N3.frac (307642451429) (1099511627776) := by simp only [q11EdgeS005G039082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082P06LogValue.hi = N3.frac (307642451463) (1099511627776) := by simp only [q11EdgeS005G039082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (307642451429 : Int) * 1099511627776 = (307642451429 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P06LogPositive.lo = q11EdgeS005G039082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (307642451463 : Int) * 1099511627776 = (307642451463 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082P06LogPositive.hi = q11EdgeS005G039082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082P06AtanMagnitude : Rat := ((12725612839188894909261533 : Rat) / 310994366790050000000000)
def q11EdgeS005G039082P06AtanReduced : Rat := ((310994366790050000000000 : Rat) / 12725612839188894909261533)
def q11EdgeS005G039082P06AtanRatio : Rat := ((310994366790050000000000 : Rat) / 12725612839188894909261533)
def q11EdgeS005G039082P06AtanDown : Rat := ((26870369763 : Rat) / 1099511627776)
def q11EdgeS005G039082P06AtanUp : Rat := ((6717592441 : Rat) / 274877906944)
def q11EdgeS005G039082P06AtanIndex : Nat := 0
theorem q11EdgeS005G039082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082P06AtanArgument = q11EdgeS005G039082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082P06AtanArgument = N3.frac (-12725612839188894909261533) (310994366790050000000000) := by simp only [q11EdgeS005G039082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-12725612839188894909261533 : Int) * 1 < (0 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G039082P06AtanArgument) = N3.frac (12725612839188894909261533) (310994366790050000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-12725612839188894909261533) (310994366790050000000000))
  have hBridge8 : q11EdgeS005G039082P06AtanMagnitude = N3.frac (12725612839188894909261533) (310994366790050000000000) := by simp only [q11EdgeS005G039082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12725612839188894909261533 : Int) * 310994366790050000000000 = (12725612839188894909261533 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G039082P06AtanArgument) = q11EdgeS005G039082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G039082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082P06AtanMagnitude = q11EdgeS005G039082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G039082P06AtanMagnitude = N3.frac (12725612839188894909261533) (310994366790050000000000) := by simp only [q11EdgeS005G039082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 310994366790050000000000 < (12725612839188894909261533 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12725612839188894909261533 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12725612839188894909261533 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 310994366790050000000000 * (12725612839188894909261533 : Int) = (310994366790050000000000 : Int) * 1 * (12725612839188894909261533 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082P06AtanMagnitude) = N3.frac (310994366790050000000000) (12725612839188894909261533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082P06AtanReduced = N3.frac (310994366790050000000000) (12725612839188894909261533) := by simp only [q11EdgeS005G039082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (12725612839188894909261533 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (12725612839188894909261533 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (310994366790050000000000 : Int) * 12725612839188894909261533 = (310994366790050000000000 : Int) * 12725612839188894909261533 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082P06AtanMagnitude) = q11EdgeS005G039082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082P06AtanIndex_exact : atIdx q11EdgeS005G039082P06AtanReduced = q11EdgeS005G039082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G039082P06AtanReduced = N3.frac (310994366790050000000000) (12725612839188894909261533) := by simp only [q11EdgeS005G039082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12725612839188894909261533 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (310994366790050000000000 : Int) * 8 < (1 : Int) * 12725612839188894909261533 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082P06AtanIndex]
theorem q11EdgeS005G039082P06AtanRatio_exact : (q11EdgeS005G039082P06AtanReduced - (q11EdgeS005G039082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082P06AtanReduced * ((q11EdgeS005G039082P06AtanIndex : Rat) / 4)) = q11EdgeS005G039082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G039082P06AtanReduced = N3.frac (310994366790050000000000) (12725612839188894909261533) := by simp only [q11EdgeS005G039082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12725612839188894909261533 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12725612839188894909261533 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((310994366790050000000000 : Int) * 1 - (0 : Int) * 12725612839188894909261533) * (12725612839188894909261533 : Int) = (310994366790050000000000 : Int) * 12725612839188894909261533 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P06AtanReduced - ((q11EdgeS005G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (310994366790050000000000) (12725612839188894909261533) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12725612839188894909261533 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (310994366790050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12725612839188894909261533 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P06AtanReduced * ((q11EdgeS005G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082P06AtanReduced * ((q11EdgeS005G039082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12725612839188894909261533 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12725612839188894909261533 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (310994366790050000000000 : Int) * 1 * (12725612839188894909261533 : Int) = (310994366790050000000000 : Int) * 12725612839188894909261533 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082P06AtanReduced - ((q11EdgeS005G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P06AtanReduced * ((q11EdgeS005G039082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (310994366790050000000000) (12725612839188894909261533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082P06AtanRatio = N3.frac (310994366790050000000000) (12725612839188894909261533) := by simp only [q11EdgeS005G039082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (12725612839188894909261533 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (12725612839188894909261533 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (310994366790050000000000 : Int) * 12725612839188894909261533 = (310994366790050000000000 : Int) * 12725612839188894909261533 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082P06AtanReduced - ((q11EdgeS005G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P06AtanReduced * ((q11EdgeS005G039082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082P06AtanDown_exact : rdn q11EdgeS005G039082P06AtanRatio = q11EdgeS005G039082P06AtanDown := by
  have hBridge1 : q11EdgeS005G039082P06AtanRatio = N3.frac (310994366790050000000000) (12725612839188894909261533) := by simp only [q11EdgeS005G039082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12725612839188894909261533 : Nat) := by decide +kernel
  have hInt3 : (26870369763 : Int) * 12725612839188894909261533 ≤ (310994366790050000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (310994366790050000000000 : Int) * 1099511627776 < ((26870369763 : Int)+1) * 12725612839188894909261533 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082P06AtanRatio) = N3.frac (26870369763) 1099511627776 := root129_rdn_cert (26870369763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26870369763 : Int) * 1099511627776 = (26870369763 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082P06AtanRatio) = q11EdgeS005G039082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082P06AtanUp_exact : rup q11EdgeS005G039082P06AtanRatio = q11EdgeS005G039082P06AtanUp := by
  have hBridge1 : q11EdgeS005G039082P06AtanRatio = N3.frac (310994366790050000000000) (12725612839188894909261533) := by simp only [q11EdgeS005G039082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12725612839188894909261533 : Nat) := by decide +kernel
  have hInt3 : ((26870369764 : Int)-1) * 12725612839188894909261533 < (310994366790050000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (310994366790050000000000 : Int) * 1099511627776 ≤ (26870369764 : Int) * 12725612839188894909261533 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082P06AtanRatio) = N3.frac (26870369764) 1099511627776 := root129_rup_cert (26870369764 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P06AtanUp = N3.frac (6717592441) (274877906944) := by simp only [q11EdgeS005G039082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26870369764 : Int) * 274877906944 = (6717592441 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082P06AtanRatio) = q11EdgeS005G039082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082P06AtanH0 : Rat := ((993968355919669093638497429481953249969938277043411500707808279561062077272535789204413035429297435308109866166913183070757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G039082P06AtanH1 : Rat := ((822060449351313894310806264289110492890560733010225089598309769899235804183281059896054701474660361 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G039082P06AtanH2 : Rat := ((135989213356168826231755451710686831090416359286147399531600650320863649557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G039082P06AtanH3 : Rat := ((16069053817219544680546051067527488921396014408631 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G039082P06AtanH4 : Rat := ((13291685864820117819682415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G039082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P06AtanP1 : Rat := ((722016771200344676169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G039082P06AtanP2 : Rat := ((521308217894570873389302049867261476516561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G039082P06AtanP3 : Rat := ((376393276284443806533519984601240328536764091192090211710534809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G039082P06AtanP4 : Rat := ((271762258044413383773676644497993012363718924127703686860973628116663486874907266721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G039082P06AtanP5 : Rat := ((196216908087342247524318020250262597295884360782712688731057180834697323736103405273031856054123655471849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G039082P06AtanP6 : Rat := ((141671898432137648439031860706339348121257802154190055475810130119822192873632545240379428031658897188485322272169112800666481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G039082P06AtanH6_exact : hsum (-q11EdgeS005G039082P06AtanDown ^ 2) 6 0 = q11EdgeS005G039082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge8 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (-722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082P06AtanH5_exact : hsum (-q11EdgeS005G039082P06AtanDown ^ 2) 5 1 = q11EdgeS005G039082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge8 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (-722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-722016771200344676169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH6)) = q11EdgeS005G039082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P06AtanDown ^ 2) 5 0 q11EdgeS005G039082P06AtanH6 q11EdgeS005G039082P06AtanH5 q11EdgeS005G039082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_852b642051f48da3 : q11EdgeS005G039082P06AtanH4 = N3.frac (13291685864820117819682415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanH4_exact : hsum (-q11EdgeS005G039082P06AtanDown ^ 2) 4 2 = q11EdgeS005G039082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge8 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (-722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P06AtanH4 = N3.frac (13291685864820117819682415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_852b642051f48da3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-722016771200344676169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-722016771200344676169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH5) = N3.frac (-722016771200344676169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-722016771200344676169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291685864820117819682415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH5)) = N3.frac (13291685864820117819682415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291685864820117819682415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291685864820117819682415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH5)) = q11EdgeS005G039082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P06AtanDown ^ 2) 4 1 q11EdgeS005G039082P06AtanH5 q11EdgeS005G039082P06AtanH4 q11EdgeS005G039082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d6dfdd961aa68c2f : q11EdgeS005G039082P06AtanH3 = N3.frac (16069053817219544680546051067527488921396014408631) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanH3_exact : hsum (-q11EdgeS005G039082P06AtanDown ^ 2) 3 3 = q11EdgeS005G039082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge8 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (-722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P06AtanH3 = N3.frac (16069053817219544680546051067527488921396014408631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6dfdd961aa68c2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P06AtanH4 = N3.frac (13291685864820117819682415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_852b642051f48da3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-722016771200344676169 : Int) * (13291685864820117819682415 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1066313345769631384926013193089184974177652015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH4) = N3.frac (-1066313345769631384926013193089184974177652015) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1066313345769631384926013193089184974177652015 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16069053817219544680546051067527488921396014408631 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH4)) = N3.frac (16069053817219544680546051067527488921396014408631) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16069053817219544680546051067527488921396014408631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16069053817219544680546051067527488921396014408631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH4)) = q11EdgeS005G039082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P06AtanDown ^ 2) 3 2 q11EdgeS005G039082P06AtanH4 q11EdgeS005G039082P06AtanH3 q11EdgeS005G039082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41a61bb440d7a717 : q11EdgeS005G039082P06AtanH2 = N3.frac (135989213356168826231755451710686831090416359286147399531600650320863649557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanH2_exact : hsum (-q11EdgeS005G039082P06AtanDown ^ 2) 2 4 = q11EdgeS005G039082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge8 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (-722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P06AtanH2 = N3.frac (135989213356168826231755451710686831090416359286147399531600650320863649557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41a61bb440d7a717
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P06AtanH3 = N3.frac (16069053817219544680546051067527488921396014408631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6dfdd961aa68c2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-722016771200344676169 : Int) * (16069053817219544680546051067527488921396014408631 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-11602126353353429231691169303578925659980154655052048752605435733614639 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH3) = N3.frac (-11602126353353429231691169303578925659980154655052048752605435733614639) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-11602126353353429231691169303578925659980154655052048752605435733614639 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135989213356168826231755451710686831090416359286147399531600650320863649557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH3)) = N3.frac (135989213356168826231755451710686831090416359286147399531600650320863649557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135989213356168826231755451710686831090416359286147399531600650320863649557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135989213356168826231755451710686831090416359286147399531600650320863649557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH3)) = q11EdgeS005G039082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P06AtanDown ^ 2) 2 3 q11EdgeS005G039082P06AtanH3 q11EdgeS005G039082P06AtanH2 q11EdgeS005G039082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2cc69294cad82cdb : q11EdgeS005G039082P06AtanH1 = N3.frac (822060449351313894310806264289110492890560733010225089598309769899235804183281059896054701474660361) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanH1_exact : hsum (-q11EdgeS005G039082P06AtanDown ^ 2) 1 5 = q11EdgeS005G039082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge8 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (-722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P06AtanH1 = N3.frac (822060449351313894310806264289110492890560733010225089598309769899235804183281059896054701474660361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cc69294cad82cdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P06AtanH2 = N3.frac (135989213356168826231755451710686831090416359286147399531600650320863649557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41a61bb440d7a717
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-722016771200344676169 : Int) * (135989213356168826231755451710686831090416359286147399531600650320863649557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-98186492745495803759030862055690410493502699028742277100416370772930080755183954261900665307133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH2) = N3.frac (-98186492745495803759030862055690410493502699028742277100416370772930080755183954261900665307133) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-98186492745495803759030862055690410493502699028742277100416370772930080755183954261900665307133 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822060449351313894310806264289110492890560733010225089598309769899235804183281059896054701474660361 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH2)) = N3.frac (822060449351313894310806264289110492890560733010225089598309769899235804183281059896054701474660361) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822060449351313894310806264289110492890560733010225089598309769899235804183281059896054701474660361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822060449351313894310806264289110492890560733010225089598309769899235804183281059896054701474660361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH2)) = q11EdgeS005G039082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P06AtanDown ^ 2) 1 4 q11EdgeS005G039082P06AtanH2 q11EdgeS005G039082P06AtanH1 q11EdgeS005G039082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d17638c211eec83 : q11EdgeS005G039082P06AtanH0 = N3.frac (993968355919669093638497429481953249969938277043411500707808279561062077272535789204413035429297435308109866166913183070757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanH0_exact : hsum (-q11EdgeS005G039082P06AtanDown ^ 2) 0 6 = q11EdgeS005G039082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge8 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (-722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P06AtanH0 = N3.frac (993968355919669093638497429481953249969938277043411500707808279561062077272535789204413035429297435308109866166913183070757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d17638c211eec83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P06AtanH1 = N3.frac (822060449351313894310806264289110492890560733010225089598309769899235804183281059896054701474660361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cc69294cad82cdb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-722016771200344676169 : Int) * (822060449351313894310806264289110492890560733010225089598309769899235804183281059896054701474660361 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-197847143790713379031451739206321646998453195839551731995572707087257203948070728000425583555629794712855042594601879003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH1) = N3.frac (-197847143790713379031451739206321646998453195839551731995572707087257203948070728000425583555629794712855042594601879003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-197847143790713379031451739206321646998453195839551731995572707087257203948070728000425583555629794712855042594601879003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993968355919669093638497429481953249969938277043411500707808279561062077272535789204413035429297435308109866166913183070757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH1)) = N3.frac (993968355919669093638497429481953249969938277043411500707808279561062077272535789204413035429297435308109866166913183070757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993968355919669093638497429481953249969938277043411500707808279561062077272535789204413035429297435308109866166913183070757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993968355919669093638497429481953249969938277043411500707808279561062077272535789204413035429297435308109866166913183070757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P06AtanDown ^ 2)) * q11EdgeS005G039082P06AtanH1)) = q11EdgeS005G039082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P06AtanDown ^ 2) 0 5 q11EdgeS005G039082P06AtanH1 q11EdgeS005G039082P06AtanH0 q11EdgeS005G039082P06AtanH1_exact hBridge33
theorem q11EdgeS005G039082P06AtanP0_exact : (q11EdgeS005G039082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G039082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dcbd42e9860ead18 : q11EdgeS005G039082P06AtanP1 = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanP1_exact : (q11EdgeS005G039082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G039082P06AtanP1 = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcbd42e9860ead18
  have hBridge2 : q11EdgeS005G039082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge10 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (722016771200344676169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P06AtanP0 * (q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (722016771200344676169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (722016771200344676169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P06AtanP0 * (q11EdgeS005G039082P06AtanDown ^ 2)) = q11EdgeS005G039082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06AtanDown ^ 2) 0 q11EdgeS005G039082P06AtanP0 q11EdgeS005G039082P06AtanP1 q11EdgeS005G039082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_512e9b62260ae4f6 : q11EdgeS005G039082P06AtanP2 = N3.frac (521308217894570873389302049867261476516561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanP2_exact : (q11EdgeS005G039082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G039082P06AtanP2 = N3.frac (521308217894570873389302049867261476516561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_512e9b62260ae4f6
  have hBridge2 : q11EdgeS005G039082P06AtanP1 = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcbd42e9860ead18
  have hBridge3 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge10 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (722016771200344676169 : Int) * (722016771200344676169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (521308217894570873389302049867261476516561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P06AtanP1 * (q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (521308217894570873389302049867261476516561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (521308217894570873389302049867261476516561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (521308217894570873389302049867261476516561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P06AtanP1 * (q11EdgeS005G039082P06AtanDown ^ 2)) = q11EdgeS005G039082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06AtanDown ^ 2) 1 q11EdgeS005G039082P06AtanP1 q11EdgeS005G039082P06AtanP2 q11EdgeS005G039082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c47143ef9ba6552f : q11EdgeS005G039082P06AtanP3 = N3.frac (376393276284443806533519984601240328536764091192090211710534809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanP3_exact : (q11EdgeS005G039082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G039082P06AtanP3 = N3.frac (376393276284443806533519984601240328536764091192090211710534809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c47143ef9ba6552f
  have hBridge2 : q11EdgeS005G039082P06AtanP2 = N3.frac (521308217894570873389302049867261476516561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_512e9b62260ae4f6
  have hBridge3 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge10 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (521308217894570873389302049867261476516561 : Int) * (722016771200344676169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (376393276284443806533519984601240328536764091192090211710534809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P06AtanP2 * (q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (376393276284443806533519984601240328536764091192090211710534809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (376393276284443806533519984601240328536764091192090211710534809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (376393276284443806533519984601240328536764091192090211710534809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P06AtanP2 * (q11EdgeS005G039082P06AtanDown ^ 2)) = q11EdgeS005G039082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06AtanDown ^ 2) 2 q11EdgeS005G039082P06AtanP2 q11EdgeS005G039082P06AtanP3 q11EdgeS005G039082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ce4d231905c5454f : q11EdgeS005G039082P06AtanP4 = N3.frac (271762258044413383773676644497993012363718924127703686860973628116663486874907266721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanP4_exact : (q11EdgeS005G039082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G039082P06AtanP4 = N3.frac (271762258044413383773676644497993012363718924127703686860973628116663486874907266721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce4d231905c5454f
  have hBridge2 : q11EdgeS005G039082P06AtanP3 = N3.frac (376393276284443806533519984601240328536764091192090211710534809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c47143ef9ba6552f
  have hBridge3 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge10 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (376393276284443806533519984601240328536764091192090211710534809 : Int) * (722016771200344676169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (271762258044413383773676644497993012363718924127703686860973628116663486874907266721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P06AtanP3 * (q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (271762258044413383773676644497993012363718924127703686860973628116663486874907266721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (271762258044413383773676644497993012363718924127703686860973628116663486874907266721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (271762258044413383773676644497993012363718924127703686860973628116663486874907266721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P06AtanP3 * (q11EdgeS005G039082P06AtanDown ^ 2)) = q11EdgeS005G039082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06AtanDown ^ 2) 3 q11EdgeS005G039082P06AtanP3 q11EdgeS005G039082P06AtanP4 q11EdgeS005G039082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e2cbb581a8ec7116 : q11EdgeS005G039082P06AtanP5 = N3.frac (196216908087342247524318020250262597295884360782712688731057180834697323736103405273031856054123655471849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanP5_exact : (q11EdgeS005G039082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G039082P06AtanP5 = N3.frac (196216908087342247524318020250262597295884360782712688731057180834697323736103405273031856054123655471849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2cbb581a8ec7116
  have hBridge2 : q11EdgeS005G039082P06AtanP4 = N3.frac (271762258044413383773676644497993012363718924127703686860973628116663486874907266721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce4d231905c5454f
  have hBridge3 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge10 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (271762258044413383773676644497993012363718924127703686860973628116663486874907266721 : Int) * (722016771200344676169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (196216908087342247524318020250262597295884360782712688731057180834697323736103405273031856054123655471849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P06AtanP4 * (q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (196216908087342247524318020250262597295884360782712688731057180834697323736103405273031856054123655471849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196216908087342247524318020250262597295884360782712688731057180834697323736103405273031856054123655471849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (196216908087342247524318020250262597295884360782712688731057180834697323736103405273031856054123655471849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P06AtanP4 * (q11EdgeS005G039082P06AtanDown ^ 2)) = q11EdgeS005G039082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06AtanDown ^ 2) 4 q11EdgeS005G039082P06AtanP4 q11EdgeS005G039082P06AtanP5 q11EdgeS005G039082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d238887da93fa336 : q11EdgeS005G039082P06AtanP6 = N3.frac (141671898432137648439031860706339348121257802154190055475810130119822192873632545240379428031658897188485322272169112800666481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanP6_exact : (q11EdgeS005G039082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G039082P06AtanP6 = N3.frac (141671898432137648439031860706339348121257802154190055475810130119822192873632545240379428031658897188485322272169112800666481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d238887da93fa336
  have hBridge2 : q11EdgeS005G039082P06AtanP5 = N3.frac (196216908087342247524318020250262597295884360782712688731057180834697323736103405273031856054123655471849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2cbb581a8ec7116
  have hBridge3 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26870369763 : Int) * (26870369763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (722016771200344676169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P06AtanDown ^ 2) = (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanDown) := pow_two q11EdgeS005G039082P06AtanDown
  have hBridge10 : (q11EdgeS005G039082P06AtanDown ^ 2) = N3.frac (722016771200344676169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196216908087342247524318020250262597295884360782712688731057180834697323736103405273031856054123655471849 : Int) * (722016771200344676169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (141671898432137648439031860706339348121257802154190055475810130119822192873632545240379428031658897188485322272169112800666481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P06AtanP5 * (q11EdgeS005G039082P06AtanDown ^ 2)) = N3.frac (141671898432137648439031860706339348121257802154190055475810130119822192873632545240379428031658897188485322272169112800666481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141671898432137648439031860706339348121257802154190055475810130119822192873632545240379428031658897188485322272169112800666481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (141671898432137648439031860706339348121257802154190055475810130119822192873632545240379428031658897188485322272169112800666481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P06AtanP5 * (q11EdgeS005G039082P06AtanDown ^ 2)) = q11EdgeS005G039082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P06AtanDown ^ 2) 5 q11EdgeS005G039082P06AtanP5 q11EdgeS005G039082P06AtanP6 q11EdgeS005G039082P06AtanP5_exact hBridge19
def q11EdgeS005G039082P06AtanSeries : QI := ⟨((419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053 : Rat) / (5005 * 2 ^ 520)), ((419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G039082P06AtanShifted : QI := ⟨((419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053 : Rat) / (5005 * 2 ^ 520)), ((419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G039082P06AtanPositive : QI := ⟨((506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673 : Rat) / (95462799072265625 * 2 ^ 520)), ((506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G039082P06AtanValue : QI := ⟨((-850121901919 : Rat) / 549755813888), ((-425060950959 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b8f5a43db9fd874c : q11EdgeS005G039082P06AtanSeries.lo = N3.frac (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea4c0135216ab230 : q11EdgeS005G039082P06AtanSeries.hi = N3.frac (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanSeries_exact : atser q11EdgeS005G039082P06AtanRatio = q11EdgeS005G039082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082P06AtanRatio q11EdgeS005G039082P06AtanDown q11EdgeS005G039082P06AtanUp q11EdgeS005G039082P06AtanH0 q11EdgeS005G039082P06AtanP6 q11EdgeS005G039082P06AtanSeries
    q11EdgeS005G039082P06AtanDown_exact q11EdgeS005G039082P06AtanUp_exact q11EdgeS005G039082P06AtanH0_exact q11EdgeS005G039082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P06AtanDown = N3.frac (26870369763) (1099511627776) := by simp only [q11EdgeS005G039082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P06AtanUp = N3.frac (6717592441) (274877906944) := by simp only [q11EdgeS005G039082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P06AtanH0 = N3.frac (993968355919669093638497429481953249969938277043411500707808279561062077272535789204413035429297435308109866166913183070757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d17638c211eec83
  have hBridge7 : q11EdgeS005G039082P06AtanP6 = N3.frac (141671898432137648439031860706339348121257802154190055475810130119822192873632545240379428031658897188485322272169112800666481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d238887da93fa336
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26870369763 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (26870369763 : Int) * (993968355919669093638497429481953249969938277043411500707808279561062077272535789204413035429297435308109866166913183070757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (26708297256282698470669496981905101362171810138443601426985544693118613353309915180573601853362441530036483936533400705430552382320591 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanH0) = N3.frac (26708297256282698470669496981905101362171810138443601426985544693118613353309915180573601853362441530036483936533400705430552382320591) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26870369763 : Int) * (141671898432137648439031860706339348121257802154190055475810130119822192873632545240379428031658897188485322272169112800666481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3806776295897718576070085858917248642174576504531784730412501098300765818328010023599820949629121837743401715351403385021564857310014003 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanP6) = N3.frac (3806776295897718576070085858917248642174576504531784730412501098300765818328010023599820949629121837743401715351403385021564857310014003) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3806776295897718576070085858917248642174576504531784730412501098300765818328010023599820949629121837743401715351403385021564857310014003 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3806776295897718576070085858917248642174576504531784730412501098300765818328010023599820949629121837743401715351403385021564857310014003 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanP6) / (13 : Rat)) = N3.frac (3806776295897718576070085858917248642174576504531784730412501098300765818328010023599820949629121837743401715351403385021564857310014003) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((26708297256282698470669496981905101362171810138443601426985544693118613353309915180573601853362441530036483936533400705430552382320591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3806776295897718576070085858917248642174576504531784730412501098300765818328010023599820949629121837743401715351403385021564857310014003 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanH0) - ((q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanP6) / (13 : Rat))) = N3.frac (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((26708297256282698470669496981905101362171810138443601426985544693118613353309915180573601853362441530036483936533400705430552382320591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3806776295897718576070085858917248642174576504531784730412501098300765818328010023599820949629121837743401715351403385021564857310014003 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (419748551963815266981531184729127620049522673795031553675925035735734179418706415980800615553514635162711549316895068682193592915479181563018995982637331101363 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanH0) + ((q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanP6) / (13 : Rat))) = N3.frac (419748551963815266981531184729127620049522673795031553675925035735734179418706415980800615553514635162711549316895068682193592915479181563018995982637331101363) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((6717592441 : Int) * 1099511627776 - (26870369763 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P06AtanUp - q11EdgeS005G039082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((419748551963815266981531184729127620049522673795031553675925035735734179418706415980800615553514635162711549316895068682193592915479181563018995982637331101363 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanH0) + ((q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P06AtanUp - q11EdgeS005G039082P06AtanDown)) = N3.frac (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082P06AtanSeries.lo = N3.frac (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8f5a43db9fd874c
  have hBridge52 : q11EdgeS005G039082P06AtanSeries.hi = N3.frac (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea4c0135216ab230
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanH0) - ((q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanP6) / (13 : Rat))) = q11EdgeS005G039082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanH0) + ((q11EdgeS005G039082P06AtanDown * q11EdgeS005G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P06AtanUp - q11EdgeS005G039082P06AtanDown)) = q11EdgeS005G039082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_47f73227a1724c30 : q11EdgeS005G039082P06AtanShifted.lo = N3.frac (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bf4a2766d397faa : q11EdgeS005G039082P06AtanShifted.hi = N3.frac (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanShifted_exact : atanS q11EdgeS005G039082P06AtanReduced = q11EdgeS005G039082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082P06AtanReduced q11EdgeS005G039082P06AtanRatio q11EdgeS005G039082P06AtanIndex q11EdgeS005G039082P06AtanSeries q11EdgeS005G039082P06AtanShifted
    q11EdgeS005G039082P06AtanIndex_exact q11EdgeS005G039082P06AtanRatio_exact q11EdgeS005G039082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P06AtanSeries.lo = N3.frac (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8f5a43db9fd874c
  have hBridge5 : q11EdgeS005G039082P06AtanSeries.hi = N3.frac (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea4c0135216ab230
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082P06AtanSeries.lo) = N3.frac (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082P06AtanSeries.hi) = N3.frac (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082P06AtanShifted.lo = N3.frac (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47f73227a1724c30
  have hBridge17 : q11EdgeS005G039082P06AtanShifted.hi = N3.frac (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bf4a2766d397faa
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082P06AtanSeries.lo) = q11EdgeS005G039082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082P06AtanSeries.hi) = q11EdgeS005G039082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_452f192f625323f5 : q11EdgeS005G039082P06AtanPositive.lo = N3.frac (506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1331ae697a5b77b4 : q11EdgeS005G039082P06AtanPositive.hi = N3.frac (506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P06AtanPositive_exact : atanP q11EdgeS005G039082P06AtanMagnitude = q11EdgeS005G039082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082P06AtanMagnitude q11EdgeS005G039082P06AtanReduced q11EdgeS005G039082P06AtanShifted q11EdgeS005G039082P06AtanPositive
    q11EdgeS005G039082P06AtanReduced_exact q11EdgeS005G039082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P06AtanMagnitude = N3.frac (12725612839188894909261533) (310994366790050000000000) := by simp only [q11EdgeS005G039082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 310994366790050000000000 < (12725612839188894909261533 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082P06AtanShifted.lo = N3.frac (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47f73227a1724c30
  have hBridge24 : q11EdgeS005G039082P06AtanShifted.hi = N3.frac (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bf4a2766d397faa
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (419748551979439618475862725847192514184637471155303287379963216345784260001631401533593542482216767208544326632550002472456233063070898681293833850595313432243 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P06AtanShifted.hi) = N3.frac (506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (419748551963815266978599966981286376745948707683665272221450611827244705176288790135109025873402067444539687185680644867131173594658600956552391042508620319053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P06AtanShifted.lo) = N3.frac (506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082P06AtanPositive.lo = N3.frac (506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_452f192f625323f5
  have hBridge46 : q11EdgeS005G039082P06AtanPositive.hi = N3.frac (506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1331ae697a5b77b4
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P06AtanShifted.hi) = q11EdgeS005G039082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P06AtanShifted.lo) = q11EdgeS005G039082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082P06AtanValue_exact : atanI q11EdgeS005G039082P06AtanArgument = q11EdgeS005G039082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082P06AtanArgument q11EdgeS005G039082P06AtanMagnitude q11EdgeS005G039082P06AtanPositive q11EdgeS005G039082P06AtanValue
    q11EdgeS005G039082P06AtanMagnitude_exact q11EdgeS005G039082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P06AtanArgument = N3.frac (-12725612839188894909261533) (310994366790050000000000) := by simp only [q11EdgeS005G039082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-12725612839188894909261533 : Int) * 1 < (0 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G039082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P06AtanPositive.lo = N3.frac (506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_452f192f625323f5
  have hBridge10 : q11EdgeS005G039082P06AtanPositive.hi = N3.frac (506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1331ae697a5b77b4
  have hBridge11 : (-q11EdgeS005G039082P06AtanPositive.hi) = N3.frac (-506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt13 : (-1700243803838 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (-506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 163549438926799859105673268838988882111680501889509626174199176443162457058763870940537772557666006552429556821954551361701779175232413503517854997862620992680171864655396864 rfl
  have hInt14 : (-506691109031990057386608161593534175914228715594818124066086008678060844600449905620021325537434303982827358156496917534957897009984516877604010536519203068164941840047795111 : Int) * 1099511627776 < ((-1700243803838 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164116960923603942082647019813453793025205366919401159253078289503260535961344052003277563684156999578374200259214211746320868205010714341120330613833916607319828135344603135 rfl
  have hBridge15 : (rdn (-q11EdgeS005G039082P06AtanPositive.hi)) = N3.frac (-1700243803838) 1099511627776 := root129_rdn_cert (-1700243803838 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G039082P06AtanPositive.lo) = N3.frac (-506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((-1700243803836 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (-506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 163549440789637034063976691282096002372987837029075822827651775201051077107981725049675831986405467390433369350840712014338768182691538066145833338771441671098583472251338751 rfl
  have hInt19 : (-506691109031692046530300968989692577565660756816052561097076677667021441376260322119511231358451037703298012320798869749685709213111458521110424345667359279657578853883843673 : Int) * 1099511627776 ≤ (-1700243803836 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164116959060766767124343597370346672763898031779834962599625690745371915912126197894139504255417538740370387730328051093683879197551589778492352272925095928901416527748661248 rfl
  have hBridge20 : (rup (-q11EdgeS005G039082P06AtanPositive.lo)) = N3.frac (-1700243803836) 1099511627776 := root129_rup_cert (-1700243803836 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P06AtanValue.lo = N3.frac (-850121901919) (549755813888) := by simp only [q11EdgeS005G039082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G039082P06AtanValue.hi = N3.frac (-425060950959) (274877906944) := by simp only [q11EdgeS005G039082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1700243803838 : Int) * 549755813888 = (-850121901919 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G039082P06AtanPositive.hi)) = q11EdgeS005G039082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1700243803836 : Int) * 274877906944 = (-425060950959 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G039082P06AtanPositive.lo)) = q11EdgeS005G039082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G039082P06 : EV := ⟨⟨((1039592657433 : Rat) / 1099511627776), ((519796328727 : Rat) / 549755813888)⟩, ⟨((307642451429 : Rat) / 2199023255552), ((307642451463 : Rat) / 2199023255552)⟩, ⟨((-850121901919 : Rat) / 549755813888), ((-425060950959 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G039082P06AtU_exact : edge q11EdgeS005G039082P06U q11EdgeS005G039082Y = q11EdgeS005G039082P06 := by
  refine q11Edge082_exact q11EdgeS005G039082P06U q11EdgeS005G039082Y q11EdgeS005G039082P06LogArgument q11EdgeS005G039082P06AtanArgument q11EdgeS005G039082P06LogValue q11EdgeS005G039082P06AtanValue q11EdgeS005G039082P06
    q11EdgeS005G039082P06LogArgument_exact q11EdgeS005G039082P06AtanArgument_exact q11EdgeS005G039082P06LogValue_exact q11EdgeS005G039082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P06U = N3.frac (-38176838517566684727784599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-38176838517566684727784599 : Int) * 1 < (0 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G039082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082P06LogValue.lo = N3.frac (307642451429) (1099511627776) := by simp only [q11EdgeS005G039082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082P06LogValue.hi = N3.frac (307642451463) (1099511627776) := by simp only [q11EdgeS005G039082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (307642451429 : Int) * (2199023255552 : Int) = (307642451429 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.lo) = N3.frac (307642451429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (307642451463 : Int) * (2199023255552 : Int) = (307642451463 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.hi) = N3.frac (307642451463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082P06AtanValue.lo = N3.frac (-850121901919) (549755813888) := by simp only [q11EdgeS005G039082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082P06AtanValue.hi = N3.frac (-425060950959) (274877906944) := by simp only [q11EdgeS005G039082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((307642451463 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1891380804089 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1891380804089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-38176838517566684727784599 : Int) * (-1891380804089 : Int) * (73013272333383934800337756739338240000 : Int) = (72206939532931182912115190936210425311 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.hi) - (1 : Rat))) = N3.frac (72206939532931182912115190936210425311) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (-850121901919 : Int) * (28520809505228099531381936226304 : Int) = (-1239295887101495610773934140625 : Int) * 6640518434631661402849 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082P06AtanValue.lo) = N3.frac (-1239295887101495610773934140625) (28520809505228099531381936226304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((72206939532931182912115190936210425311 : Int) * 28520809505228099531381936226304 + (-1239295887101495610773934140625 : Int) * 73013272333383934800337756739338240000) * (73013272333383934800337756739338240000 : Int) = (69034342061951354148533919536210425311 : Int) * 73013272333383934800337756739338240000 * 28520809505228099531381936226304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P06AtanValue.lo)) = N3.frac (69034342061951354148533919536210425311) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((307642451429 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1891380804123 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1891380804123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-38176838517566684727784599 : Int) * (-1891380804123 : Int) * (73013272333383934800337756739338240000 : Int) = (72206939534229195421712458216955101677 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.lo) - (1 : Rat))) = N3.frac (72206939534229195421712458216955101677) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14260404752614049765690968113152 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (-425060950959 : Int) * (14260404752614049765690968113152 : Int) = (-619647943550018912339802890625 : Int) * 6640518434631661402849 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082P06AtanValue.hi) = N3.frac (-619647943550018912339802890625) (14260404752614049765690968113152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14260404752614049765690968113152 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((72206939534229195421712458216955101677 : Int) * 14260404752614049765690968113152 + (-619647943550018912339802890625 : Int) * 73013272333383934800337756739338240000) * (73013272333383934800337756739338240000 : Int) = (69034342063253098590532667416955101677 : Int) * 73013272333383934800337756739338240000 * 14260404752614049765690968113152 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P06AtanValue.hi)) = N3.frac (69034342063253098590532667416955101677) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (73013272333383934800337756739338240000 : Nat) := by decide +kernel
  have hInt79 : (1039592657433 : Int) * 73013272333383934800337756739338240000 ≤ (69034342061951354148533919536210425311 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (69034342061951354148533919536210425311 : Int) * 1099511627776 < ((1039592657433 : Int)+1) * 73013272333383934800337756739338240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P06AtanValue.lo))) = N3.frac (1039592657433) 1099511627776 := root129_rdn_cert (1039592657433 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (73013272333383934800337756739338240000 : Nat) := by decide +kernel
  have hInt83 : ((1039592657454 : Int)-1) * 73013272333383934800337756739338240000 < (69034342063253098590532667416955101677 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (69034342063253098590532667416955101677 : Int) * 1099511627776 ≤ (1039592657454 : Int) * 73013272333383934800337756739338240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P06AtanValue.hi))) = N3.frac (1039592657454) 1099511627776 := root129_rup_cert (1039592657454 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082P06.g.lo = N3.frac (1039592657433) (1099511627776) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1039592657433 : Int) * 1099511627776 = (1039592657433 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P06AtanValue.lo))) = q11EdgeS005G039082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082P06.g.hi = N3.frac (519796328727) (549755813888) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1039592657454 : Int) * 549755813888 = (519796328727 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P06AtanValue.hi))) = q11EdgeS005G039082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082P06.l.lo = N3.frac (307642451429) (2199023255552) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (307642451429 : Int) * 2199023255552 = (307642451429 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.lo) = q11EdgeS005G039082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082P06.l.hi = N3.frac (307642451463) (2199023255552) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (307642451463 : Int) * 2199023255552 = (307642451463 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P06LogValue.hi) = q11EdgeS005G039082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082P06.a.lo = N3.frac (-850121901919) (549755813888) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-850121901919 : Int) * 549755813888 = (-850121901919 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082P06AtanValue.lo = q11EdgeS005G039082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082P06.a.hi = N3.frac (-425060950959) (274877906944) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-425060950959 : Int) * 274877906944 = (-425060950959 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082P06AtanValue.hi = q11EdgeS005G039082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082P06_exact : edge (q11EdgeS005G039082X - pinnedEdge 6) q11EdgeS005G039082Y = q11EdgeS005G039082P06 := by
  rw [q11EdgeS005G039082P06U_exact]
  exact q11EdgeS005G039082P06AtU_exact

end Li2Lean.P0.Q11Data
end
