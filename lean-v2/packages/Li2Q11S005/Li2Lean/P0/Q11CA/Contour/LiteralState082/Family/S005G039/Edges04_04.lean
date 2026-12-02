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

def q11EdgeS005G039082P04U : Rat := ((-29876190474277107974223349 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082P04LogArgument : Rat := ((893457214720862503304665913736233020253819736775801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082P04AtanArgument : Rat := ((-29876190474277107974223349 : Rat) / 932983100370150000000000)
theorem q11EdgeS005G039082P04U_exact : q11EdgeS005G039082X - pinnedEdge 4 = q11EdgeS005G039082P04U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 32 - (24 : Int) * 33202592173158307014245000) * (33202592173158307014245000 : Int) = (-29876190474277107974223349 : Int) * 33202592173158307014245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X - pinnedEdge 4) = N3.frac (-29876190474277107974223349) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082P04U = N3.frac (-29876190474277107974223349) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-29876190474277107974223349 : Int) * 33202592173158307014245000 = (-29876190474277107974223349 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X - pinnedEdge 4) = q11EdgeS005G039082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082P04LogArgument_exact : q11EdgeS005G039082P04U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082P04LogArgument := by
  have hBridge1 : q11EdgeS005G039082P04U = N3.frac (-29876190474277107974223349) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29876190474277107974223349 : Int) * (-29876190474277107974223349 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (892586757255286205915598902713733020253819736775801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P04U * q11EdgeS005G039082P04U) = N3.frac (892586757255286205915598902713733020253819736775801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04U ^ 2) = (q11EdgeS005G039082P04U * q11EdgeS005G039082P04U) := pow_two q11EdgeS005G039082P04U
  have hBridge8 : (q11EdgeS005G039082P04U ^ 2) = N3.frac (892586757255286205915598902713733020253819736775801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((892586757255286205915598902713733020253819736775801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (893457214720862503304665913736233020253819736775801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082P04U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (893457214720862503304665913736233020253819736775801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082P04LogArgument = N3.frac (893457214720862503304665913736233020253819736775801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (893457214720862503304665913736233020253819736775801 : Int) * 1102412127017073268393229134119529166632920025000000 = (893457214720862503304665913736233020253819736775801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082P04U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082P04AtanArgument_exact : q11EdgeS005G039082P04U / q11EdgeS005G039082Y = q11EdgeS005G039082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G039082P04U = N3.frac (-29876190474277107974223349) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29876190474277107974223349 : Int) * 6640518434631661402849 * (932983100370150000000000 : Int) = (-29876190474277107974223349 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P04U / q11EdgeS005G039082Y) = N3.frac (-29876190474277107974223349) (932983100370150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082P04AtanArgument = N3.frac (-29876190474277107974223349) (932983100370150000000000) := by simp only [q11EdgeS005G039082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-29876190474277107974223349 : Int) * 932983100370150000000000 = (-29876190474277107974223349 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P04U / q11EdgeS005G039082Y) = q11EdgeS005G039082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082P04LogK : Int := 0
def q11EdgeS005G039082P04LogDown : Rat := ((891106485887 : Rat) / 1099511627776)
def q11EdgeS005G039082P04LogUp : Rat := ((6961769421 : Rat) / 8589934592)
def q11EdgeS005G039082P04LogY : Rat := ((-208405141889 : Rat) / 1990618113663)
theorem q11EdgeS005G039082P04LogK_exact : logRed q11EdgeS005G039082P04LogArgument = q11EdgeS005G039082P04LogK := by
  have hBridge1 : q11EdgeS005G039082P04LogArgument = N3.frac (893457214720862503304665913736233020253819736775801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (65128009849908032384933407413989034880798366864201 : Int) * 893457214720862503304665913736233020253819736775801 + (-52783427227221116524197303697734240670857855585702 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082P04LogArgument.num = (893457214720862503304665913736233020253819736775801 : Int) ∧ q11EdgeS005G039082P04LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (65128009849908032384933407413989034880798366864201) (-52783427227221116524197303697734240670857855585702) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 169 ≤ 893457214720862503304665913736233020253819736775801 := by decide +kernel
  have hInt6 : (893457214720862503304665913736233020253819736775801 : Nat) < 2 ^ (169 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 893457214720862503304665913736233020253819736775801 = 169 := N3.log2 hInt5 hInt6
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
  have hInt21 : (893457214720862503304665913736233020253819736775801 : Int) * 1 * (1102412127017073268393229134119529166632920025000000 : Int) = (893457214720862503304665913736233020253819736775801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P04LogArgument / pow2z (0 : Int)) = N3.frac (893457214720862503304665913736233020253819736775801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (893457214720862503304665913736233020253819736775801 : Int) * 3 ≤ (4 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G039082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1102412127017073268393229134119529166632920025000000 ≤ (893457214720862503304665913736233020253819736775801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (169 : Int) - 169 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 893457214720862503304665913736233020253819736775801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G039082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G039082P04LogDown_exact : rdn (q11EdgeS005G039082P04LogArgument / pow2z q11EdgeS005G039082P04LogK) = q11EdgeS005G039082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G039082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P04LogArgument = N3.frac (893457214720862503304665913736233020253819736775801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (893457214720862503304665913736233020253819736775801 : Int) * 1 * (1102412127017073268393229134119529166632920025000000 : Int) = (893457214720862503304665913736233020253819736775801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P04LogArgument / pow2z q11EdgeS005G039082P04LogK) = N3.frac (893457214720862503304665913736233020253819736775801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1102412127017073268393229134119529166632920025000000 : Nat) := by decide +kernel
  have hInt17 : (891106485887 : Int) * 1102412127017073268393229134119529166632920025000000 ≤ (893457214720862503304665913736233020253819736775801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (893457214720862503304665913736233020253819736775801 : Int) * 1099511627776 < ((891106485887 : Int)+1) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G039082P04LogArgument / pow2z q11EdgeS005G039082P04LogK)) = N3.frac (891106485887) 1099511627776 := root129_rdn_cert (891106485887 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082P04LogDown = N3.frac (891106485887) (1099511627776) := by simp only [q11EdgeS005G039082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (891106485887 : Int) * 1099511627776 = (891106485887 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G039082P04LogArgument / pow2z q11EdgeS005G039082P04LogK)) = q11EdgeS005G039082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082P04LogUp_exact : rup (q11EdgeS005G039082P04LogArgument / pow2z q11EdgeS005G039082P04LogK) = q11EdgeS005G039082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G039082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P04LogArgument = N3.frac (893457214720862503304665913736233020253819736775801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (893457214720862503304665913736233020253819736775801 : Int) * 1 * (1102412127017073268393229134119529166632920025000000 : Int) = (893457214720862503304665913736233020253819736775801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P04LogArgument / pow2z q11EdgeS005G039082P04LogK) = N3.frac (893457214720862503304665913736233020253819736775801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1102412127017073268393229134119529166632920025000000 : Nat) := by decide +kernel
  have hInt17 : ((891106485888 : Int)-1) * 1102412127017073268393229134119529166632920025000000 < (893457214720862503304665913736233020253819736775801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (893457214720862503304665913736233020253819736775801 : Int) * 1099511627776 ≤ (891106485888 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G039082P04LogArgument / pow2z q11EdgeS005G039082P04LogK)) = N3.frac (891106485888) 1099511627776 := root129_rup_cert (891106485888 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082P04LogUp = N3.frac (6961769421) (8589934592) := by simp only [q11EdgeS005G039082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (891106485888 : Int) * 8589934592 = (6961769421 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G039082P04LogArgument / pow2z q11EdgeS005G039082P04LogK)) = q11EdgeS005G039082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082P04LogY_exact : logCoordinate q11EdgeS005G039082P04LogDown = q11EdgeS005G039082P04LogY := by
  have hBridge1 : q11EdgeS005G039082P04LogDown = N3.frac (891106485887) (1099511627776) := by simp only [q11EdgeS005G039082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((891106485887 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-208405141889 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082P04LogDown - (1 : Rat)) = N3.frac (-208405141889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((891106485887 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1990618113663 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P04LogDown + (1 : Rat)) = N3.frac (1990618113663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-208405141889 : Int) * 1099511627776 * (1990618113663 : Int) = (-208405141889 : Int) * 1099511627776 * (1990618113663 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082P04LogDown - (1 : Rat)) / (q11EdgeS005G039082P04LogDown + (1 : Rat))) = N3.frac (-208405141889) (1990618113663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082P04LogDown = ((q11EdgeS005G039082P04LogDown - (1 : Rat)) / (q11EdgeS005G039082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082P04LogDown = N3.frac (-208405141889) (1990618113663) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-208405141889 : Int) * 1990618113663 = (-208405141889 : Int) * 1990618113663 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082P04LogDown = q11EdgeS005G039082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082P04LogH0 : Rat := ((53930758298695184373080363558202026131380972275326229997074169266685879714078394977654397930166209072253886452323334768310164 : Rat) / 53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695)
def q11EdgeS005G039082P04LogH1 : Rat := ((4550029609966476625407918444036919140895271206182410486247383445010806801305018638184647335741744989 : Rat) / 13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655)
def q11EdgeS005G039082P04LogH2 : Rat := ((689820847676437969968286510310476729829992243394998478320667505710122123424 : Rat) / 3422081900077657846782358156076475560331572683968788726323424305413448605495)
def q11EdgeS005G039082P04LogH3 : Rat := ((174206396880019897938741295403415863457341354553655 : Rat) / 1209045184548727553289535874626362364029729692331597)
def q11EdgeS005G039082P04LogH4 : Rat := ((4886562171929734695827572 : Rat) / 43588165218875644260053259)
def q11EdgeS005G039082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P04LogP1 : Rat := ((43432703165774222488321 : Rat) / 3962560474443240387277569)
def q11EdgeS005G039082P04LogP2 : Rat := ((1886399704286254168263426764933351960981399041 : Rat) / 15701885513619838354409556813329381351035450549761)
def q11EdgeS005G039082P04LogP3 : Rat := ((81931438408269148552949880478495675227140817535122968431718863100161 : Rat) / 62219670910502869941497421019572282915119503344887067751334987371153611009)
def q11EdgeS005G039082P04LogP4 : Rat := ((3558503844331267172643730335640091680765511543463616890294820086194489685882084797675719681 : Rat) / 246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121)
def q11EdgeS005G039082P04LogP5 : Rat := ((154555441185106368738801946066789213444553387128007113894754140952499684668001189712971012188473111893668292345601 : Rat) / 976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849)
def q11EdgeS005G039082P04LogP6 : Rat := ((6712760599648001030641303359213214981349341232818109346745978134113875373658160321598949256496514508287827656942847952191555083918225921 : Rat) / 3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081)
theorem q11EdgeS005G039082P04LogH6_exact : hsum (q11EdgeS005G039082P04LogY ^ 2) 6 0 = q11EdgeS005G039082P04LogH6 := by
  have hBridge1 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge8 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082P04LogH5_exact : hsum (q11EdgeS005G039082P04LogY ^ 2) 5 1 = q11EdgeS005G039082P04LogH5 := by
  have hBridge1 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge8 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43432703165774222488321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3962560474443240387277569 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH6)) = q11EdgeS005G039082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 5 0 q11EdgeS005G039082P04LogH6 q11EdgeS005G039082P04LogH5 q11EdgeS005G039082P04LogH6_exact hBridge32
theorem q11EdgeS005G039082P04LogH4_exact : hsum (q11EdgeS005G039082P04LogY ^ 2) 4 2 = q11EdgeS005G039082P04LogH4 := by
  have hBridge1 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge8 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P04LogH4 = N3.frac (4886562171929734695827572) (43588165218875644260053259) := by simp only [q11EdgeS005G039082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43588165218875644260053259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43432703165774222488321 : Int) * (1 : Int) * (43588165218875644260053259 : Int) = (43432703165774222488321 : Int) * 3962560474443240387277569 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH5) = N3.frac (43432703165774222488321) (43588165218875644260053259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43588165218875644260053259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (43588165218875644260053259 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43588165218875644260053259 + (43432703165774222488321 : Int) * 9) * (43588165218875644260053259 : Int) = (4886562171929734695827572 : Int) * 9 * 43588165218875644260053259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH5)) = N3.frac (4886562171929734695827572) (43588165218875644260053259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43588165218875644260053259 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43588165218875644260053259 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4886562171929734695827572 : Int) * 43588165218875644260053259 = (4886562171929734695827572 : Int) * 43588165218875644260053259 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH5)) = q11EdgeS005G039082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 4 1 q11EdgeS005G039082P04LogH5 q11EdgeS005G039082P04LogH4 q11EdgeS005G039082P04LogH5_exact hBridge32
theorem q11EdgeS005G039082P04LogH3_exact : hsum (q11EdgeS005G039082P04LogY ^ 2) 3 3 = q11EdgeS005G039082P04LogH3 := by
  have hBridge1 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge8 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P04LogH3 = N3.frac (174206396880019897938741295403415863457341354553655) (1209045184548727553289535874626362364029729692331597) := by simp only [q11EdgeS005G039082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P04LogH4 = N3.frac (4886562171929734695827572) (43588165218875644260053259) := by simp only [q11EdgeS005G039082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43588165218875644260053259 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (172720740649818221898505124946623194861389956047371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43432703165774222488321 : Int) * (4886562171929734695827572 : Int) * (172720740649818221898505124946623194861389956047371 : Int) = (212236604314525148605167208113238370850199786612 : Int) * 3962560474443240387277569 * 43588165218875644260053259 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH4) = N3.frac (212236604314525148605167208113238370850199786612) (172720740649818221898505124946623194861389956047371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (172720740649818221898505124946623194861389956047371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1209045184548727553289535874626362364029729692331597 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 172720740649818221898505124946623194861389956047371 + (212236604314525148605167208113238370850199786612 : Int) * 7) * (1209045184548727553289535874626362364029729692331597 : Int) = (174206396880019897938741295403415863457341354553655 : Int) * 7 * 172720740649818221898505124946623194861389956047371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH4)) = N3.frac (174206396880019897938741295403415863457341354553655) (1209045184548727553289535874626362364029729692331597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1209045184548727553289535874626362364029729692331597 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1209045184548727553289535874626362364029729692331597 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (174206396880019897938741295403415863457341354553655 : Int) * 1209045184548727553289535874626362364029729692331597 = (174206396880019897938741295403415863457341354553655 : Int) * 1209045184548727553289535874626362364029729692331597 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH4)) = q11EdgeS005G039082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 3 2 q11EdgeS005G039082P04LogH4 q11EdgeS005G039082P04LogH3 q11EdgeS005G039082P04LogH4_exact hBridge32
theorem q11EdgeS005G039082P04LogH2_exact : hsum (q11EdgeS005G039082P04LogY ^ 2) 2 4 = q11EdgeS005G039082P04LogH2 := by
  have hBridge1 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge8 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P04LogH2 = N3.frac (689820847676437969968286510310476729829992243394998478320667505710122123424) (3422081900077657846782358156076475560331572683968788726323424305413448605495) := by simp only [q11EdgeS005G039082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P04LogH3 = N3.frac (174206396880019897938741295403415863457341354553655) (1209045184548727553289535874626362364029729692331597) := by simp only [q11EdgeS005G039082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1209045184548727553289535874626362364029729692331597 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (684416380015531569356471631215295112066314536793757745264684861082689721099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43432703165774222488321 : Int) * (174206396880019897938741295403415863457341354553655 : Int) * (684416380015531569356471631215295112066314536793757745264684861082689721099 : Int) = (1080893532181280122362975819036323552735541320248146611196528925486480465 : Int) * 3962560474443240387277569 * 1209045184548727553289535874626362364029729692331597 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH3) = N3.frac (1080893532181280122362975819036323552735541320248146611196528925486480465) (684416380015531569356471631215295112066314536793757745264684861082689721099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (684416380015531569356471631215295112066314536793757745264684861082689721099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3422081900077657846782358156076475560331572683968788726323424305413448605495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 684416380015531569356471631215295112066314536793757745264684861082689721099 + (1080893532181280122362975819036323552735541320248146611196528925486480465 : Int) * 5) * (3422081900077657846782358156076475560331572683968788726323424305413448605495 : Int) = (689820847676437969968286510310476729829992243394998478320667505710122123424 : Int) * 5 * 684416380015531569356471631215295112066314536793757745264684861082689721099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH3)) = N3.frac (689820847676437969968286510310476729829992243394998478320667505710122123424) (3422081900077657846782358156076475560331572683968788726323424305413448605495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3422081900077657846782358156076475560331572683968788726323424305413448605495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3422081900077657846782358156076475560331572683968788726323424305413448605495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (689820847676437969968286510310476729829992243394998478320667505710122123424 : Int) * 3422081900077657846782358156076475560331572683968788726323424305413448605495 = (689820847676437969968286510310476729829992243394998478320667505710122123424 : Int) * 3422081900077657846782358156076475560331572683968788726323424305413448605495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH3)) = q11EdgeS005G039082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 2 3 q11EdgeS005G039082P04LogH3 q11EdgeS005G039082P04LogH2 q11EdgeS005G039082P04LogH3_exact hBridge32
theorem q11EdgeS005G039082P04LogH1_exact : hsum (q11EdgeS005G039082P04LogY ^ 2) 1 5 = q11EdgeS005G039082P04LogH1 := by
  have hBridge1 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge8 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P04LogH1 = N3.frac (4550029609966476625407918444036919140895271206182410486247383445010806801305018638184647335741744989) (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655) := by simp only [q11EdgeS005G039082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P04LogH2 = N3.frac (689820847676437969968286510310476729829992243394998478320667505710122123424) (3422081900077657846782358156076475560331572683968788726323424305413448605495) := by simp only [q11EdgeS005G039082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3422081900077657846782358156076475560331572683968788726323424305413448605495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43432703165774222488321 : Int) * (689820847676437969968286510310476729829992243394998478320667505710122123424 : Int) * (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 : Int) = (29960784114693485127351525782179300447815188937672144196505644258940112492206664663474121560531104 : Int) * 3962560474443240387277569 * 3422081900077657846782358156076475560331572683968788726323424305413448605495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH2) = N3.frac (29960784114693485127351525782179300447815188937672144196505644258940112492206664663474121560531104) (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 + (29960784114693485127351525782179300447815188937672144196505644258940112492206664663474121560531104 : Int) * 3) * (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 : Int) = (4550029609966476625407918444036919140895271206182410486247383445010806801305018638184647335741744989 : Int) * 3 * 13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH2)) = N3.frac (4550029609966476625407918444036919140895271206182410486247383445010806801305018638184647335741744989) (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4550029609966476625407918444036919140895271206182410486247383445010806801305018638184647335741744989 : Int) * 13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 = (4550029609966476625407918444036919140895271206182410486247383445010806801305018638184647335741744989 : Int) * 13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH2)) = q11EdgeS005G039082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 1 4 q11EdgeS005G039082P04LogH2 q11EdgeS005G039082P04LogH1 q11EdgeS005G039082P04LogH2_exact hBridge32
theorem q11EdgeS005G039082P04LogH0_exact : hsum (q11EdgeS005G039082P04LogY ^ 2) 0 6 = q11EdgeS005G039082P04LogH0 := by
  have hBridge1 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge8 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P04LogH0 = N3.frac (53930758298695184373080363558202026131380972275326229997074169266685879714078394977654397930166209072253886452323334768310164) (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695) := by simp only [q11EdgeS005G039082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P04LogH1 = N3.frac (4550029609966476625407918444036919140895271206182410486247383445010806801305018638184647335741744989) (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655) := by simp only [q11EdgeS005G039082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43432703165774222488321 : Int) * (4550029609966476625407918444036919140895271206182410486247383445010806801305018638184647335741744989 : Int) * (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 : Int) = (197620085445157440118815493454700574977010420771946757958278608810773764778615697251508484353639905652901007110618212773469 : Int) * 3962560474443240387277569 * 13560206477555349420841700754764219521342368051734215026152633402255600066438435920563519642543641655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH1) = N3.frac (197620085445157440118815493454700574977010420771946757958278608810773764778615697251508484353639905652901007110618212773469) (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 + (197620085445157440118815493454700574977010420771946757958278608810773764778615697251508484353639905652901007110618212773469 : Int) * 1) * (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 : Int) = (53930758298695184373080363558202026131380972275326229997074169266685879714078394977654397930166209072253886452323334768310164 : Int) * 1 * 53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH1)) = N3.frac (53930758298695184373080363558202026131380972275326229997074169266685879714078394977654397930166209072253886452323334768310164) (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53930758298695184373080363558202026131380972275326229997074169266685879714078394977654397930166209072253886452323334768310164 : Int) * 53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 = (53930758298695184373080363558202026131380972275326229997074169266685879714078394977654397930166209072253886452323334768310164 : Int) * 53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P04LogY ^ 2) * q11EdgeS005G039082P04LogH1)) = q11EdgeS005G039082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 0 5 q11EdgeS005G039082P04LogH1 q11EdgeS005G039082P04LogH0 q11EdgeS005G039082P04LogH1_exact hBridge32
theorem q11EdgeS005G039082P04LogP0_exact : (q11EdgeS005G039082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P04LogP0 := by
  have hBridge1 : q11EdgeS005G039082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082P04LogP1_exact : (q11EdgeS005G039082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P04LogP1 := by
  have hBridge1 : q11EdgeS005G039082P04LogP1 = N3.frac (43432703165774222488321) (3962560474443240387277569) := by simp only [q11EdgeS005G039082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge10 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (43432703165774222488321 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1 * 3962560474443240387277569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P04LogP0 * (q11EdgeS005G039082P04LogY ^ 2)) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43432703165774222488321 : Int) * 3962560474443240387277569 = (43432703165774222488321 : Int) * 3962560474443240387277569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P04LogP0 * (q11EdgeS005G039082P04LogY ^ 2)) = q11EdgeS005G039082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 0 q11EdgeS005G039082P04LogP0 q11EdgeS005G039082P04LogP1 q11EdgeS005G039082P04LogP0_exact hBridge19
theorem q11EdgeS005G039082P04LogP2_exact : (q11EdgeS005G039082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P04LogP2 := by
  have hBridge1 : q11EdgeS005G039082P04LogP2 = N3.frac (1886399704286254168263426764933351960981399041) (15701885513619838354409556813329381351035450549761) := by simp only [q11EdgeS005G039082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P04LogP1 = N3.frac (43432703165774222488321) (3962560474443240387277569) := by simp only [q11EdgeS005G039082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge10 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge9.trans hBridge8
  have hInt11 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15701885513619838354409556813329381351035450549761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43432703165774222488321 : Int) * (43432703165774222488321 : Int) * (15701885513619838354409556813329381351035450549761 : Int) = (1886399704286254168263426764933351960981399041 : Int) * 3962560474443240387277569 * 3962560474443240387277569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P04LogP1 * (q11EdgeS005G039082P04LogY ^ 2)) = N3.frac (1886399704286254168263426764933351960981399041) (15701885513619838354409556813329381351035450549761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15701885513619838354409556813329381351035450549761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15701885513619838354409556813329381351035450549761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1886399704286254168263426764933351960981399041 : Int) * 15701885513619838354409556813329381351035450549761 = (1886399704286254168263426764933351960981399041 : Int) * 15701885513619838354409556813329381351035450549761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P04LogP1 * (q11EdgeS005G039082P04LogY ^ 2)) = q11EdgeS005G039082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 1 q11EdgeS005G039082P04LogP1 q11EdgeS005G039082P04LogP2 q11EdgeS005G039082P04LogP1_exact hBridge19
theorem q11EdgeS005G039082P04LogP3_exact : (q11EdgeS005G039082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P04LogP3 := by
  have hBridge1 : q11EdgeS005G039082P04LogP3 = N3.frac (81931438408269148552949880478495675227140817535122968431718863100161) (62219670910502869941497421019572282915119503344887067751334987371153611009) := by simp only [q11EdgeS005G039082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P04LogP2 = N3.frac (1886399704286254168263426764933351960981399041) (15701885513619838354409556813329381351035450549761) := by simp only [q11EdgeS005G039082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge10 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge9.trans hBridge8
  have hInt11 : (15701885513619838354409556813329381351035450549761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62219670910502869941497421019572282915119503344887067751334987371153611009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1886399704286254168263426764933351960981399041 : Int) * (43432703165774222488321 : Int) * (62219670910502869941497421019572282915119503344887067751334987371153611009 : Int) = (81931438408269148552949880478495675227140817535122968431718863100161 : Int) * 15701885513619838354409556813329381351035450549761 * 3962560474443240387277569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P04LogP2 * (q11EdgeS005G039082P04LogY ^ 2)) = N3.frac (81931438408269148552949880478495675227140817535122968431718863100161) (62219670910502869941497421019572282915119503344887067751334987371153611009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62219670910502869941497421019572282915119503344887067751334987371153611009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62219670910502869941497421019572282915119503344887067751334987371153611009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81931438408269148552949880478495675227140817535122968431718863100161 : Int) * 62219670910502869941497421019572282915119503344887067751334987371153611009 = (81931438408269148552949880478495675227140817535122968431718863100161 : Int) * 62219670910502869941497421019572282915119503344887067751334987371153611009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P04LogP2 * (q11EdgeS005G039082P04LogY ^ 2)) = q11EdgeS005G039082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 2 q11EdgeS005G039082P04LogP2 q11EdgeS005G039082P04LogP3 q11EdgeS005G039082P04LogP2_exact hBridge19
theorem q11EdgeS005G039082P04LogP4_exact : (q11EdgeS005G039082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P04LogP4 := by
  have hBridge1 : q11EdgeS005G039082P04LogP4 = N3.frac (3558503844331267172643730335640091680765511543463616890294820086194489685882084797675719681) (246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121) := by simp only [q11EdgeS005G039082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P04LogP3 = N3.frac (81931438408269148552949880478495675227140817535122968431718863100161) (62219670910502869941497421019572282915119503344887067751334987371153611009) := by simp only [q11EdgeS005G039082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge10 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge9.trans hBridge8
  have hInt11 : (62219670910502869941497421019572282915119503344887067751334987371153611009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (81931438408269148552949880478495675227140817535122968431718863100161 : Int) * (43432703165774222488321 : Int) * (246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121 : Int) = (3558503844331267172643730335640091680765511543463616890294820086194489685882084797675719681 : Int) * 62219670910502869941497421019572282915119503344887067751334987371153611009 * 3962560474443240387277569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P04LogP3 * (q11EdgeS005G039082P04LogY ^ 2)) = N3.frac (3558503844331267172643730335640091680765511543463616890294820086194489685882084797675719681) (246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3558503844331267172643730335640091680765511543463616890294820086194489685882084797675719681 : Int) * 246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121 = (3558503844331267172643730335640091680765511543463616890294820086194489685882084797675719681 : Int) * 246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P04LogP3 * (q11EdgeS005G039082P04LogY ^ 2)) = q11EdgeS005G039082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 3 q11EdgeS005G039082P04LogP3 q11EdgeS005G039082P04LogP4 q11EdgeS005G039082P04LogP3_exact hBridge19
theorem q11EdgeS005G039082P04LogP5_exact : (q11EdgeS005G039082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P04LogP5 := by
  have hBridge1 : q11EdgeS005G039082P04LogP5 = N3.frac (154555441185106368738801946066789213444553387128007113894754140952499684668001189712971012188473111893668292345601) (976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849) := by simp only [q11EdgeS005G039082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P04LogP4 = N3.frac (3558503844331267172643730335640091680765511543463616890294820086194489685882084797675719681) (246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121) := by simp only [q11EdgeS005G039082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge10 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge9.trans hBridge8
  have hInt11 : (246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3558503844331267172643730335640091680765511543463616890294820086194489685882084797675719681 : Int) * (43432703165774222488321 : Int) * (976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849 : Int) = (154555441185106368738801946066789213444553387128007113894754140952499684668001189712971012188473111893668292345601 : Int) * 246549208682824534924394559177531264024406691849713000475502425495556364844335198555700357137157121 * 3962560474443240387277569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P04LogP4 * (q11EdgeS005G039082P04LogY ^ 2)) = N3.frac (154555441185106368738801946066789213444553387128007113894754140952499684668001189712971012188473111893668292345601) (976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (154555441185106368738801946066789213444553387128007113894754140952499684668001189712971012188473111893668292345601 : Int) * 976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849 = (154555441185106368738801946066789213444553387128007113894754140952499684668001189712971012188473111893668292345601 : Int) * 976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P04LogP4 * (q11EdgeS005G039082P04LogY ^ 2)) = q11EdgeS005G039082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 4 q11EdgeS005G039082P04LogP4 q11EdgeS005G039082P04LogP5 q11EdgeS005G039082P04LogP4_exact hBridge19
theorem q11EdgeS005G039082P04LogP6_exact : (q11EdgeS005G039082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P04LogP6 := by
  have hBridge1 : q11EdgeS005G039082P04LogP6 = N3.frac (6712760599648001030641303359213214981349341232818109346745978134113875373658160321598949256496514508287827656942847952191555083918225921) (3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081) := by simp only [q11EdgeS005G039082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P04LogP5 = N3.frac (154555441185106368738801946066789213444553387128007113894754140952499684668001189712971012188473111893668292345601) (976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849) := by simp only [q11EdgeS005G039082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge10 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge9.trans hBridge8
  have hInt11 : (976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (154555441185106368738801946066789213444553387128007113894754140952499684668001189712971012188473111893668292345601 : Int) * (43432703165774222488321 : Int) * (3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081 : Int) = (6712760599648001030641303359213214981349341232818109346745978134113875373658160321598949256496514508287827656942847952191555083918225921 : Int) * 976966149331818671508391782995405919207344760991896058893016193779547380896359623280052535378410348483654280822049391918849 * 3962560474443240387277569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P04LogP5 * (q11EdgeS005G039082P04LogY ^ 2)) = N3.frac (6712760599648001030641303359213214981349341232818109346745978134113875373658160321598949256496514508287827656942847952191555083918225921) (3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6712760599648001030641303359213214981349341232818109346745978134113875373658160321598949256496514508287827656942847952191555083918225921 : Int) * 3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081 = (6712760599648001030641303359213214981349341232818109346745978134113875373658160321598949256496514508287827656942847952191555083918225921 : Int) * 3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P04LogP5 * (q11EdgeS005G039082P04LogY ^ 2)) = q11EdgeS005G039082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04LogY ^ 2) 5 q11EdgeS005G039082P04LogP5 q11EdgeS005G039082P04LogP6 q11EdgeS005G039082P04LogP5_exact hBridge19
def q11EdgeS005G039082P04LogPositive : QI := ⟨((-115535281257 : Rat) / 549755813888), ((-231070562511 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P04LogPositive_exact : logPos q11EdgeS005G039082P04LogArgument q11EdgeS005G039082P04LogK = q11EdgeS005G039082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082P04LogArgument q11EdgeS005G039082P04LogK q11EdgeS005G039082P04LogDown q11EdgeS005G039082P04LogUp q11EdgeS005G039082P04LogY q11EdgeS005G039082P04LogH0 q11EdgeS005G039082P04LogP6 q11EdgeS005G039082P04LogPositive
    q11EdgeS005G039082P04LogDown_exact q11EdgeS005G039082P04LogUp_exact q11EdgeS005G039082P04LogY_exact q11EdgeS005G039082P04LogH0_exact q11EdgeS005G039082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P04LogDown = N3.frac (891106485887) (1099511627776) := by simp only [q11EdgeS005G039082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P04LogUp = N3.frac (6961769421) (8589934592) := by simp only [q11EdgeS005G039082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P04LogY = N3.frac (-208405141889) (1990618113663) := by simp only [q11EdgeS005G039082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082P04LogH0 = N3.frac (53930758298695184373080363558202026131380972275326229997074169266685879714078394977654397930166209072253886452323334768310164) (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695) := by simp only [q11EdgeS005G039082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082P04LogP6 = N3.frac (6712760599648001030641303359213214981349341232818109346745978134113875373658160321598949256496514508287827656942847952191555083918225921) (3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081) := by simp only [q11EdgeS005G039082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (891106485887 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1990618113663 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-208405141889 : Int) * 1 < (0 : Int) * 1990618113663 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G039082P04LogY) = N3.frac (208405141889) (1990618113663) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-208405141889) (1990618113663))
  have hInt18 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-208405141889 : Int) * (53930758298695184373080363558202026131380972275326229997074169266685879714078394977654397930166209072253886452323334768310164 : Int) * (106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785 : Int) = (-11239447335420934142832828679346798165637737282554138136303690300880473842605294656187449785041156715056310259128139416095326669180859796 : Int) * 1990618113663 * 53733138213250026932961548064747325556403961854554283239115890657875105949299779280402889445812569166600985445212716555536695 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogH0) = N3.frac (-11239447335420934142832828679346798165637737282554138136303690300880473842605294656187449785041156715056310259128139416095326669180859796) (106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-11239447335420934142832828679346798165637737282554138136303690300880473842605294656187449785041156715056310259128139416095326669180859796 : Int) * (106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785 : Int) = (-22478894670841868285665657358693596331275474565108276272607380601760947685210589312374899570082313430112620518256278832190653338361719592 : Int) * 1 * 106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogH0)) = N3.frac (-22478894670841868285665657358693596331275474565108276272607380601760947685210589312374899570082313430112620518256278832190653338361719592) (106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7706254917605581090200648827596606019829977282533803805755399814372703723555046345185011518577199107312726641698662089999055446234745715599684437264038857880703 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (208405141889 : Int) * (6712760599648001030641303359213214981349341232818109346745978134113875373658160321598949256496514508287827656942847952191555083918225921 : Int) * (7706254917605581090200648827596606019829977282533803805755399814372703723555046345185011518577199107312726641698662089999055446234745715599684437264038857880703 : Int) = (1398973825236530378246019063240722403591969948302136261737312673480093668530891794805538891153467161133671789296752643440234125771537175139162704769 : Int) * 1990618113663 * 3871287448211277032641253855081069843511078298063270407978776155084034007649126519383600442615821819289572984765498916717397348655146731020085998081 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) = N3.frac (1398973825236530378246019063240722403591969948302136261737312673480093668530891794805538891153467161133671789296752643440234125771537175139162704769) (7706254917605581090200648827596606019829977282533803805755399814372703723555046345185011518577199107312726641698662089999055446234745715599684437264038857880703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1990618113663 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-208405141889 : Int) * (-208405141889 : Int) * (3962560474443240387277569 : Int) = (43432703165774222488321 : Int) * 1990618113663 * 1990618113663 := by decide +kernel
  have hBridge37 : (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) = N3.frac (43432703165774222488321) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G039082P04LogY ^ 2) = (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogY) := pow_two q11EdgeS005G039082P04LogY
  have hBridge39 : (q11EdgeS005G039082P04LogY ^ 2) = N3.frac (43432703165774222488321) (3962560474443240387277569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3962560474443240387277569 - (43432703165774222488321 : Int) * 1) * (3962560474443240387277569 : Int) = (3919127771277466164789248 : Int) * 1 * 3962560474443240387277569 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2)) = N3.frac (3919127771277466164789248) (3962560474443240387277569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7706254917605581090200648827596606019829977282533803805755399814372703723555046345185011518577199107312726641698662089999055446234745715599684437264038857880703 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3962560474443240387277569 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7621788450906879511599967001421722534547182503608877776657772949765560135096500517493066697157473831467083567677042172236709407863781917482976970953014930046976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3919127771277466164789248 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1398973825236530378246019063240722403591969948302136261737312673480093668530891794805538891153467161133671789296752643440234125771537175139162704769 : Int) * 3962560474443240387277569 * (7621788450906879511599967001421722534547182503608877776657772949765560135096500517493066697157473831467083567677042172236709407863781917482976970953014930046976 : Int) = (1398973825236530378246019063240722403591969948302136261737312673480093668530891794805538891153467161133671789296752643440234125771537175139162704769 : Int) * 7706254917605581090200648827596606019829977282533803805755399814372703723555046345185011518577199107312726641698662089999055446234745715599684437264038857880703 * (3919127771277466164789248 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) / ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2))) = N3.frac (1398973825236530378246019063240722403591969948302136261737312673480093668530891794805538891153467161133671789296752643440234125771537175139162704769) (7621788450906879511599967001421722534547182503608877776657772949765560135096500517493066697157473831467083567677042172236709407863781917482976970953014930046976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7621788450906879511599967001421722534547182503608877776657772949765560135096500517493066697157473831467083567677042172236709407863781917482976970953014930046976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3810894225453439755799983500710861267273591251804438888328886474882780067548250258746533348578736915733541783838521086118354703931890958741488485476507465023488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1398973825236530378246019063240722403591969948302136261737312673480093668530891794805538891153467161133671789296752643440234125771537175139162704769 : Int) * (3810894225453439755799983500710861267273591251804438888328886474882780067548250258746533348578736915733541783838521086118354703931890958741488485476507465023488 : Int) = (1398973825236530378246019063240722403591969948302136261737312673480093668530891794805538891153467161133671789296752643440234125771537175139162704769 : Int) * 1 * 7621788450906879511599967001421722534547182503608877776657772949765560135096500517493066697157473831467083567677042172236709407863781917482976970953014930046976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) / ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2)))) = N3.frac (1398973825236530378246019063240722403591969948302136261737312673480093668530891794805538891153467161133671789296752643440234125771537175139162704769) (3810894225453439755799983500710861267273591251804438888328886474882780067548250258746533348578736915733541783838521086118354703931890958741488485476507465023488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G039082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G039082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G039082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((6961769421 : Int) * 1099511627776 - (891106485887 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G039082P04LogUp - q11EdgeS005G039082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (891106485887 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (891106485887 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (891106485887 : Int) = (1 : Int) * 1099511627776 * (891106485887 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P04LogUp - q11EdgeS005G039082P04LogDown) / q11EdgeS005G039082P04LogDown) = N3.frac (1) (891106485887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3810894225453439755799983500710861267273591251804438888328886474882780067548250258746533348578736915733541783838521086118354703931890958741488485476507465023488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-22478894670841868285665657358693596331275474565108276272607380601760947685210589312374899570082313430112620518256278832190653338361719592 : Int) * 3810894225453439755799983500710861267273591251804438888328886474882780067548250258746533348578736915733541783838521086118354703931890958741488485476507465023488 - (1398973825236530378246019063240722403591969948302136261737312673480093668530891794805538891153467161133671789296752643440234125771537175139162704769 : Int) * 106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785) * (209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840 : Int) = (-44048830186135644880836207911011576376651020324076396264177927148147145487865624292670673576607656452558386762997327688229134115530386252177343833448251725035703 : Int) * 106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785 * 3810894225453439755799983500710861267273591251804438888328886474882780067548250258746533348578736915733541783838521086118354703931890958741488485476507465023488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) / ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2))))) = N3.frac (-44048830186135644880836207911011576376651020324076396264177927148147145487865624292670673576607656452558386762997327688229134115530386252177343833448251725035703) (209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G039082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-44048830186135644880836207911011576376651020324076396264177927148147145487865624292670673576607656452558386762997327688229134115530386252177343833448251725035703 : Int) * 1 + (0 : Int) * 209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840) * (209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840 : Int) = (-44048830186135644880836207911011576376651020324076396264177927148147145487865624292670673576607656452558386762997327688229134115530386252177343833448251725035703 : Int) * 209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) / ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2))))) + ((q11EdgeS005G039082P04LogK : Rat) * L2.lo)) = N3.frac (-44048830186135644880836207911011576376651020324076396264177927148147145487865624292670673576607656452558386762997327688229134115530386252177343833448251725035703) (209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3810894225453439755799983500710861267273591251804438888328886474882780067548250258746533348578736915733541783838521086118354703931890958741488485476507465023488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-22478894670841868285665657358693596331275474565108276272607380601760947685210589312374899570082313430112620518256278832190653338361719592 : Int) * 3810894225453439755799983500710861267273591251804438888328886474882780067548250258746533348578736915733541783838521086118354703931890958741488485476507465023488 + (1398973825236530378246019063240722403591969948302136261737312673480093668530891794805538891153467161133671789296752643440234125771537175139162704769 : Int) * 106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785) * (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 : Int) = (-14682943395327252586686729856468171426564846953227093189954897386452013697927604663044091826393015724843835125090874597135497108250653499447491581394314609170371 : Int) * 106962158231253030845875862166759629387813006456532654467085891837227507500641395546857851331278147888674969628346256063562346579477363785 * 3810894225453439755799983500710861267273591251804438888328886474882780067548250258746533348578736915733541783838521086118354703931890958741488485476507465023488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) / ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2))))) = N3.frac (-14682943395327252586686729856468171426564846953227093189954897386452013697927604663044091826393015724843835125090874597135497108250653499447491581394314609170371) (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (891106485887 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-14682943395327252586686729856468171426564846953227093189954897386452013697927604663044091826393015724843835125090874597135497108250653499447491581394314609170371 : Int) * 891106485887 + (1 : Int) * 69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280) * (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 : Int) = (-14682943395248848495548543791813849754973246090248748679884412975317344520094834871039509512938499755644275495085744281474263539080385002241582633387254167508931 : Int) * 69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 * 891106485887 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) / ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2))))) + ((q11EdgeS005G039082P04LogUp - q11EdgeS005G039082P04LogDown) / q11EdgeS005G039082P04LogDown)) = N3.frac (-14682943395248848495548543791813849754973246090248748679884412975317344520094834871039509512938499755644275495085744281474263539080385002241582633387254167508931) (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G039082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-14682943395248848495548543791813849754973246090248748679884412975317344520094834871039509512938499755644275495085744281474263539080385002241582633387254167508931 : Int) * 1 + (0 : Int) * 69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280) * (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 : Int) = (-14682943395248848495548543791813849754973246090248748679884412975317344520094834871039509512938499755644275495085744281474263539080385002241582633387254167508931 : Int) * 69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) / ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2))))) + ((q11EdgeS005G039082P04LogUp - q11EdgeS005G039082P04LogDown) / q11EdgeS005G039082P04LogDown)) + ((q11EdgeS005G039082P04LogK : Rat) * L2.hi)) = N3.frac (-14682943395248848495548543791813849754973246090248748679884412975317344520094834871039509512938499755644275495085744281474263539080385002241582633387254167508931) (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840 : Nat) := by decide +kernel
  have hInt114 : (-231070562514 : Int) * 209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840 ≤ (-44048830186135644880836207911011576376651020324076396264177927148147145487865624292670673576607656452558386762997327688229134115530386252177343833448251725035703 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-44048830186135644880836207911011576376651020324076396264177927148147145487865624292670673576607656452558386762997327688229134115530386252177343833448251725035703 : Int) * 1099511627776 < ((-231070562514 : Int)+1) * 209599182399939186568999092539097369700047518849244138858088756118552903715153764231059334171830530365344798111118659736509508716254002730781866701207910576291840 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) / ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2))))) + ((q11EdgeS005G039082P04LogK : Rat) * L2.lo))) = N3.frac (-231070562514) 1099511627776 := root129_rdn_cert (-231070562514 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 : Nat) := by decide +kernel
  have hInt118 : ((-231070562511 : Int)-1) * 69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 < (-14682943395248848495548543791813849754973246090248748679884412975317344520094834871039509512938499755644275495085744281474263539080385002241582633387254167508931 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-14682943395248848495548543791813849754973246090248748679884412975317344520094834871039509512938499755644275495085744281474263539080385002241582633387254167508931 : Int) * 1099511627776 ≤ (-231070562511 : Int) * 69866394133313062189666364179699123233349172949748046286029585372850967905051254743686444723943510121781599370372886578836502905418000910260622233735970192097280 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) / ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2))))) + ((q11EdgeS005G039082P04LogUp - q11EdgeS005G039082P04LogDown) / q11EdgeS005G039082P04LogDown)) + ((q11EdgeS005G039082P04LogK : Rat) * L2.hi))) = N3.frac (-231070562511) 1099511627776 := root129_rup_cert (-231070562511 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G039082P04LogPositive.lo = N3.frac (-115535281257) (549755813888) := by simp only [q11EdgeS005G039082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G039082P04LogPositive.hi = N3.frac (-231070562511) (1099511627776) := by simp only [q11EdgeS005G039082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-231070562514 : Int) * 549755813888 = (-115535281257 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) / ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2))))) + ((q11EdgeS005G039082P04LogK : Rat) * L2.lo))) = q11EdgeS005G039082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-231070562511 : Int) * 1099511627776 = (-231070562511 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G039082P04LogY * q11EdgeS005G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P04LogY) * q11EdgeS005G039082P04LogP6) / ((1 : Rat) - (q11EdgeS005G039082P04LogY ^ 2))))) + ((q11EdgeS005G039082P04LogUp - q11EdgeS005G039082P04LogDown) / q11EdgeS005G039082P04LogDown)) + ((q11EdgeS005G039082P04LogK : Rat) * L2.hi))) = q11EdgeS005G039082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G039082P04LogValue : QI := ⟨((-115535281257 : Rat) / 549755813888), ((-231070562511 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P04LogValue_exact : logI q11EdgeS005G039082P04LogArgument = q11EdgeS005G039082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082P04LogArgument q11EdgeS005G039082P04LogK q11EdgeS005G039082P04LogPositive q11EdgeS005G039082P04LogValue q11EdgeS005G039082P04LogK_exact q11EdgeS005G039082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P04LogArgument = N3.frac (893457214720862503304665913736233020253819736775801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (893457214720862503304665913736233020253819736775801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P04LogPositive.lo = N3.frac (-115535281257) (549755813888) := by simp only [q11EdgeS005G039082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082P04LogPositive.hi = N3.frac (-231070562511) (1099511627776) := by simp only [q11EdgeS005G039082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082P04LogValue.lo = N3.frac (-115535281257) (549755813888) := by simp only [q11EdgeS005G039082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082P04LogValue.hi = N3.frac (-231070562511) (1099511627776) := by simp only [q11EdgeS005G039082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-115535281257 : Int) * 549755813888 = (-115535281257 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P04LogPositive.lo = q11EdgeS005G039082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-231070562511 : Int) * 1099511627776 = (-231070562511 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082P04LogPositive.hi = q11EdgeS005G039082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082P04AtanMagnitude : Rat := ((29876190474277107974223349 : Rat) / 932983100370150000000000)
def q11EdgeS005G039082P04AtanReduced : Rat := ((932983100370150000000000 : Rat) / 29876190474277107974223349)
def q11EdgeS005G039082P04AtanRatio : Rat := ((932983100370150000000000 : Rat) / 29876190474277107974223349)
def q11EdgeS005G039082P04AtanDown : Rat := ((34335895945 : Rat) / 1099511627776)
def q11EdgeS005G039082P04AtanUp : Rat := ((17167947973 : Rat) / 549755813888)
def q11EdgeS005G039082P04AtanIndex : Nat := 0
theorem q11EdgeS005G039082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082P04AtanArgument = q11EdgeS005G039082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082P04AtanArgument = N3.frac (-29876190474277107974223349) (932983100370150000000000) := by simp only [q11EdgeS005G039082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-29876190474277107974223349 : Int) * 1 < (0 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G039082P04AtanArgument) = N3.frac (29876190474277107974223349) (932983100370150000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-29876190474277107974223349) (932983100370150000000000))
  have hBridge8 : q11EdgeS005G039082P04AtanMagnitude = N3.frac (29876190474277107974223349) (932983100370150000000000) := by simp only [q11EdgeS005G039082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (29876190474277107974223349 : Int) * 932983100370150000000000 = (29876190474277107974223349 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G039082P04AtanArgument) = q11EdgeS005G039082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G039082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082P04AtanMagnitude = q11EdgeS005G039082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G039082P04AtanMagnitude = N3.frac (29876190474277107974223349) (932983100370150000000000) := by simp only [q11EdgeS005G039082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 932983100370150000000000 < (29876190474277107974223349 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (29876190474277107974223349 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (29876190474277107974223349 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 932983100370150000000000 * (29876190474277107974223349 : Int) = (932983100370150000000000 : Int) * 1 * (29876190474277107974223349 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082P04AtanMagnitude) = N3.frac (932983100370150000000000) (29876190474277107974223349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082P04AtanReduced = N3.frac (932983100370150000000000) (29876190474277107974223349) := by simp only [q11EdgeS005G039082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (29876190474277107974223349 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (29876190474277107974223349 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (932983100370150000000000 : Int) * 29876190474277107974223349 = (932983100370150000000000 : Int) * 29876190474277107974223349 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082P04AtanMagnitude) = q11EdgeS005G039082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082P04AtanIndex_exact : atIdx q11EdgeS005G039082P04AtanReduced = q11EdgeS005G039082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G039082P04AtanReduced = N3.frac (932983100370150000000000) (29876190474277107974223349) := by simp only [q11EdgeS005G039082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29876190474277107974223349 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (932983100370150000000000 : Int) * 8 < (1 : Int) * 29876190474277107974223349 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082P04AtanIndex]
theorem q11EdgeS005G039082P04AtanRatio_exact : (q11EdgeS005G039082P04AtanReduced - (q11EdgeS005G039082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082P04AtanReduced * ((q11EdgeS005G039082P04AtanIndex : Rat) / 4)) = q11EdgeS005G039082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G039082P04AtanReduced = N3.frac (932983100370150000000000) (29876190474277107974223349) := by simp only [q11EdgeS005G039082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29876190474277107974223349 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29876190474277107974223349 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((932983100370150000000000 : Int) * 1 - (0 : Int) * 29876190474277107974223349) * (29876190474277107974223349 : Int) = (932983100370150000000000 : Int) * 29876190474277107974223349 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P04AtanReduced - ((q11EdgeS005G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (932983100370150000000000) (29876190474277107974223349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29876190474277107974223349 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (932983100370150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29876190474277107974223349 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P04AtanReduced * ((q11EdgeS005G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082P04AtanReduced * ((q11EdgeS005G039082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29876190474277107974223349 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29876190474277107974223349 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (932983100370150000000000 : Int) * 1 * (29876190474277107974223349 : Int) = (932983100370150000000000 : Int) * 29876190474277107974223349 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082P04AtanReduced - ((q11EdgeS005G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P04AtanReduced * ((q11EdgeS005G039082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (932983100370150000000000) (29876190474277107974223349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082P04AtanRatio = N3.frac (932983100370150000000000) (29876190474277107974223349) := by simp only [q11EdgeS005G039082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (29876190474277107974223349 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (29876190474277107974223349 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (932983100370150000000000 : Int) * 29876190474277107974223349 = (932983100370150000000000 : Int) * 29876190474277107974223349 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082P04AtanReduced - ((q11EdgeS005G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P04AtanReduced * ((q11EdgeS005G039082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082P04AtanDown_exact : rdn q11EdgeS005G039082P04AtanRatio = q11EdgeS005G039082P04AtanDown := by
  have hBridge1 : q11EdgeS005G039082P04AtanRatio = N3.frac (932983100370150000000000) (29876190474277107974223349) := by simp only [q11EdgeS005G039082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (29876190474277107974223349 : Nat) := by decide +kernel
  have hInt3 : (34335895945 : Int) * 29876190474277107974223349 ≤ (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 < ((34335895945 : Int)+1) * 29876190474277107974223349 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082P04AtanRatio) = N3.frac (34335895945) 1099511627776 := root129_rdn_cert (34335895945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34335895945 : Int) * 1099511627776 = (34335895945 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082P04AtanRatio) = q11EdgeS005G039082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082P04AtanUp_exact : rup q11EdgeS005G039082P04AtanRatio = q11EdgeS005G039082P04AtanUp := by
  have hBridge1 : q11EdgeS005G039082P04AtanRatio = N3.frac (932983100370150000000000) (29876190474277107974223349) := by simp only [q11EdgeS005G039082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (29876190474277107974223349 : Nat) := by decide +kernel
  have hInt3 : ((34335895946 : Int)-1) * 29876190474277107974223349 < (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 ≤ (34335895946 : Int) * 29876190474277107974223349 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082P04AtanRatio) = N3.frac (34335895946) 1099511627776 := root129_rup_cert (34335895946 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P04AtanUp = N3.frac (17167947973) (549755813888) := by simp only [q11EdgeS005G039082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34335895946 : Int) * 549755813888 = (17167947973 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082P04AtanRatio) = q11EdgeS005G039082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082P04AtanH0 : Rat := ((1788917794537734725411877647055916759544377159973912653995027137225929306690334568271400958219448378861838483293521155251793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G039082P04AtanH1 : Rat := ((493124498159806108087633366225284784164723859895053851597389835048939225413954085400485987694529791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G039082P04AtanH2 : Rat := ((1223572756096166408204907480720123085312770233339763776907554758947179819893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G039082P04AtanH3 : Rat := ((144579004054044756900992842141292746844382191319199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G039082P04AtanH4 : Rat := ((13287573432007808114780711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G039082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P04AtanP1 : Rat := ((1178953750345867443025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G039082P04AtanP2 : Rat := ((1389931945454585938034094475644651621150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G039082P04AtanP3 : Rat := ((1638665479819211754295704719563519047761602453318037677130640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G039082P04AtanP4 : Rat := ((1931910812995170059249405196751389095650829345468688752400134623245878941848937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G039082P04AtanP5 : Rat := ((2277633498314389526282796852047167518179203930579975606162849963572778044346661135155418407792505869140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G039082P04AtanP6 : Rat := ((2685224554751127485181910462228475302698638712178478382993940843411909421947793580964777108198352516997559860810723222900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G039082P04AtanH6_exact : hsum (-q11EdgeS005G039082P04AtanDown ^ 2) 6 0 = q11EdgeS005G039082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge8 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (-1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082P04AtanH5_exact : hsum (-q11EdgeS005G039082P04AtanDown ^ 2) 5 1 = q11EdgeS005G039082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge8 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (-1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1178953750345867443025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH6)) = q11EdgeS005G039082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P04AtanDown ^ 2) 5 0 q11EdgeS005G039082P04AtanH6 q11EdgeS005G039082P04AtanH5 q11EdgeS005G039082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_24bfcdb7175384ab : q11EdgeS005G039082P04AtanH4 = N3.frac (13287573432007808114780711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanH4_exact : hsum (-q11EdgeS005G039082P04AtanDown ^ 2) 4 2 = q11EdgeS005G039082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge8 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (-1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P04AtanH4 = N3.frac (13287573432007808114780711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24bfcdb7175384ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1178953750345867443025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1178953750345867443025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH5) = N3.frac (-1178953750345867443025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1178953750345867443025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287573432007808114780711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH5)) = N3.frac (13287573432007808114780711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287573432007808114780711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287573432007808114780711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH5)) = q11EdgeS005G039082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P04AtanDown ^ 2) 4 1 q11EdgeS005G039082P04AtanH5 q11EdgeS005G039082P04AtanH4 q11EdgeS005G039082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0f165522162941a0 : q11EdgeS005G039082P04AtanH3 = N3.frac (144579004054044756900992842141292746844382191319199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanH3_exact : hsum (-q11EdgeS005G039082P04AtanDown ^ 2) 3 3 = q11EdgeS005G039082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge8 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (-1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P04AtanH3 = N3.frac (144579004054044756900992842141292746844382191319199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f165522162941a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P04AtanH4 = N3.frac (13287573432007808114780711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24bfcdb7175384ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1178953750345867443025 : Int) * (13287573432007808114780711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15665434530661714453136613945610300222161490775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH4) = N3.frac (-15665434530661714453136613945610300222161490775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15665434530661714453136613945610300222161490775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144579004054044756900992842141292746844382191319199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH4)) = N3.frac (144579004054044756900992842141292746844382191319199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144579004054044756900992842141292746844382191319199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144579004054044756900992842141292746844382191319199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH4)) = q11EdgeS005G039082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P04AtanDown ^ 2) 3 2 q11EdgeS005G039082P04AtanH4 q11EdgeS005G039082P04AtanH3 q11EdgeS005G039082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_79f69b1c2e531928 : q11EdgeS005G039082P04AtanH2 = N3.frac (1223572756096166408204907480720123085312770233339763776907554758947179819893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanH2_exact : hsum (-q11EdgeS005G039082P04AtanDown ^ 2) 2 4 = q11EdgeS005G039082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge8 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (-1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P04AtanH2 = N3.frac (1223572756096166408204907480720123085312770233339763776907554758947179819893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79f69b1c2e531928
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P04AtanH3 = N3.frac (144579004054044756900992842141292746844382191319199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f165522162941a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1178953750345867443025 : Int) * (144579004054044756900992842141292746844382191319199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-170451959050786439263537458943889231135221439008032214143667709721136975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH3) = N3.frac (-170451959050786439263537458943889231135221439008032214143667709721136975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-170451959050786439263537458943889231135221439008032214143667709721136975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223572756096166408204907480720123085312770233339763776907554758947179819893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH3)) = N3.frac (1223572756096166408204907480720123085312770233339763776907554758947179819893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223572756096166408204907480720123085312770233339763776907554758947179819893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223572756096166408204907480720123085312770233339763776907554758947179819893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH3)) = q11EdgeS005G039082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P04AtanDown ^ 2) 2 3 q11EdgeS005G039082P04AtanH3 q11EdgeS005G039082P04AtanH2 q11EdgeS005G039082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34a9ebb79485332f : q11EdgeS005G039082P04AtanH1 = N3.frac (493124498159806108087633366225284784164723859895053851597389835048939225413954085400485987694529791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanH1_exact : hsum (-q11EdgeS005G039082P04AtanDown ^ 2) 1 5 = q11EdgeS005G039082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge8 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (-1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P04AtanH1 = N3.frac (493124498159806108087633366225284784164723859895053851597389835048939225413954085400485987694529791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34a9ebb79485332f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P04AtanH2 = N3.frac (1223572756096166408204907480720123085312770233339763776907554758947179819893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79f69b1c2e531928
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1178953750345867443025 : Int) * (1223572756096166408204907480720123085312770233339763776907554758947179819893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-288507137924120945616647899881754308500884769332938260376776357993531241373881654818254387819265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH2) = N3.frac (-288507137924120945616647899881754308500884769332938260376776357993531241373881654818254387819265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-288507137924120945616647899881754308500884769332938260376776357993531241373881654818254387819265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493124498159806108087633366225284784164723859895053851597389835048939225413954085400485987694529791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH2)) = N3.frac (493124498159806108087633366225284784164723859895053851597389835048939225413954085400485987694529791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493124498159806108087633366225284784164723859895053851597389835048939225413954085400485987694529791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493124498159806108087633366225284784164723859895053851597389835048939225413954085400485987694529791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH2)) = q11EdgeS005G039082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P04AtanDown ^ 2) 1 4 q11EdgeS005G039082P04AtanH2 q11EdgeS005G039082P04AtanH1 q11EdgeS005G039082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d0b05a557611c4de : q11EdgeS005G039082P04AtanH0 = N3.frac (1788917794537734725411877647055916759544377159973912653995027137225929306690334568271400958219448378861838483293521155251793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanH0_exact : hsum (-q11EdgeS005G039082P04AtanDown ^ 2) 0 6 = q11EdgeS005G039082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge8 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (-1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P04AtanH0 = N3.frac (1788917794537734725411877647055916759544377159973912653995027137225929306690334568271400958219448378861838483293521155251793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0b05a557611c4de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P04AtanH1 = N3.frac (493124498159806108087633366225284784164723859895053851597389835048939225413954085400485987694529791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34a9ebb79485332f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1178953750345867443025 : Int) * (493124498159806108087633366225284784164723859895053851597389835048939225413954085400485987694529791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-581370976492927219674339142170469366108954456739240396619796856739495367336379606943271603687138323242414883592857657775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH1) = N3.frac (-581370976492927219674339142170469366108954456739240396619796856739495367336379606943271603687138323242414883592857657775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-581370976492927219674339142170469366108954456739240396619796856739495367336379606943271603687138323242414883592857657775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788917794537734725411877647055916759544377159973912653995027137225929306690334568271400958219448378861838483293521155251793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH1)) = N3.frac (1788917794537734725411877647055916759544377159973912653995027137225929306690334568271400958219448378861838483293521155251793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788917794537734725411877647055916759544377159973912653995027137225929306690334568271400958219448378861838483293521155251793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788917794537734725411877647055916759544377159973912653995027137225929306690334568271400958219448378861838483293521155251793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P04AtanDown ^ 2)) * q11EdgeS005G039082P04AtanH1)) = q11EdgeS005G039082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P04AtanDown ^ 2) 0 5 q11EdgeS005G039082P04AtanH1 q11EdgeS005G039082P04AtanH0 q11EdgeS005G039082P04AtanH1_exact hBridge33
theorem q11EdgeS005G039082P04AtanP0_exact : (q11EdgeS005G039082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G039082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf682a73b1ded24b : q11EdgeS005G039082P04AtanP1 = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanP1_exact : (q11EdgeS005G039082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G039082P04AtanP1 = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf682a73b1ded24b
  have hBridge2 : q11EdgeS005G039082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge10 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1178953750345867443025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P04AtanP0 * (q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1178953750345867443025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1178953750345867443025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P04AtanP0 * (q11EdgeS005G039082P04AtanDown ^ 2)) = q11EdgeS005G039082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04AtanDown ^ 2) 0 q11EdgeS005G039082P04AtanP0 q11EdgeS005G039082P04AtanP1 q11EdgeS005G039082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ac2667896e6cece8 : q11EdgeS005G039082P04AtanP2 = N3.frac (1389931945454585938034094475644651621150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanP2_exact : (q11EdgeS005G039082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G039082P04AtanP2 = N3.frac (1389931945454585938034094475644651621150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac2667896e6cece8
  have hBridge2 : q11EdgeS005G039082P04AtanP1 = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf682a73b1ded24b
  have hBridge3 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge10 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1178953750345867443025 : Int) * (1178953750345867443025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1389931945454585938034094475644651621150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P04AtanP1 * (q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (1389931945454585938034094475644651621150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1389931945454585938034094475644651621150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1389931945454585938034094475644651621150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P04AtanP1 * (q11EdgeS005G039082P04AtanDown ^ 2)) = q11EdgeS005G039082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04AtanDown ^ 2) 1 q11EdgeS005G039082P04AtanP1 q11EdgeS005G039082P04AtanP2 q11EdgeS005G039082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6ba6668345ea50d4 : q11EdgeS005G039082P04AtanP3 = N3.frac (1638665479819211754295704719563519047761602453318037677130640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanP3_exact : (q11EdgeS005G039082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G039082P04AtanP3 = N3.frac (1638665479819211754295704719563519047761602453318037677130640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ba6668345ea50d4
  have hBridge2 : q11EdgeS005G039082P04AtanP2 = N3.frac (1389931945454585938034094475644651621150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac2667896e6cece8
  have hBridge3 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge10 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1389931945454585938034094475644651621150625 : Int) * (1178953750345867443025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1638665479819211754295704719563519047761602453318037677130640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P04AtanP2 * (q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (1638665479819211754295704719563519047761602453318037677130640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1638665479819211754295704719563519047761602453318037677130640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1638665479819211754295704719563519047761602453318037677130640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P04AtanP2 * (q11EdgeS005G039082P04AtanDown ^ 2)) = q11EdgeS005G039082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04AtanDown ^ 2) 2 q11EdgeS005G039082P04AtanP2 q11EdgeS005G039082P04AtanP3 q11EdgeS005G039082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f07c021898e012d8 : q11EdgeS005G039082P04AtanP4 = N3.frac (1931910812995170059249405196751389095650829345468688752400134623245878941848937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanP4_exact : (q11EdgeS005G039082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G039082P04AtanP4 = N3.frac (1931910812995170059249405196751389095650829345468688752400134623245878941848937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f07c021898e012d8
  have hBridge2 : q11EdgeS005G039082P04AtanP3 = N3.frac (1638665479819211754295704719563519047761602453318037677130640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ba6668345ea50d4
  have hBridge3 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge10 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1638665479819211754295704719563519047761602453318037677130640625 : Int) * (1178953750345867443025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1931910812995170059249405196751389095650829345468688752400134623245878941848937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P04AtanP3 * (q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (1931910812995170059249405196751389095650829345468688752400134623245878941848937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1931910812995170059249405196751389095650829345468688752400134623245878941848937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1931910812995170059249405196751389095650829345468688752400134623245878941848937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P04AtanP3 * (q11EdgeS005G039082P04AtanDown ^ 2)) = q11EdgeS005G039082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04AtanDown ^ 2) 3 q11EdgeS005G039082P04AtanP3 q11EdgeS005G039082P04AtanP4 q11EdgeS005G039082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c0d962a5844a142 : q11EdgeS005G039082P04AtanP5 = N3.frac (2277633498314389526282796852047167518179203930579975606162849963572778044346661135155418407792505869140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanP5_exact : (q11EdgeS005G039082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G039082P04AtanP5 = N3.frac (2277633498314389526282796852047167518179203930579975606162849963572778044346661135155418407792505869140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c0d962a5844a142
  have hBridge2 : q11EdgeS005G039082P04AtanP4 = N3.frac (1931910812995170059249405196751389095650829345468688752400134623245878941848937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f07c021898e012d8
  have hBridge3 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge10 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1931910812995170059249405196751389095650829345468688752400134623245878941848937890625 : Int) * (1178953750345867443025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2277633498314389526282796852047167518179203930579975606162849963572778044346661135155418407792505869140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P04AtanP4 * (q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (2277633498314389526282796852047167518179203930579975606162849963572778044346661135155418407792505869140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2277633498314389526282796852047167518179203930579975606162849963572778044346661135155418407792505869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2277633498314389526282796852047167518179203930579975606162849963572778044346661135155418407792505869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P04AtanP4 * (q11EdgeS005G039082P04AtanDown ^ 2)) = q11EdgeS005G039082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04AtanDown ^ 2) 4 q11EdgeS005G039082P04AtanP4 q11EdgeS005G039082P04AtanP5 q11EdgeS005G039082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_75ff3a43de7fbc95 : q11EdgeS005G039082P04AtanP6 = N3.frac (2685224554751127485181910462228475302698638712178478382993940843411909421947793580964777108198352516997559860810723222900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanP6_exact : (q11EdgeS005G039082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G039082P04AtanP6 = N3.frac (2685224554751127485181910462228475302698638712178478382993940843411909421947793580964777108198352516997559860810723222900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_75ff3a43de7fbc95
  have hBridge2 : q11EdgeS005G039082P04AtanP5 = N3.frac (2277633498314389526282796852047167518179203930579975606162849963572778044346661135155418407792505869140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c0d962a5844a142
  have hBridge3 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34335895945 : Int) * (34335895945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1178953750345867443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P04AtanDown ^ 2) = (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanDown) := pow_two q11EdgeS005G039082P04AtanDown
  have hBridge10 : (q11EdgeS005G039082P04AtanDown ^ 2) = N3.frac (1178953750345867443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2277633498314389526282796852047167518179203930579975606162849963572778044346661135155418407792505869140625 : Int) * (1178953750345867443025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2685224554751127485181910462228475302698638712178478382993940843411909421947793580964777108198352516997559860810723222900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P04AtanP5 * (q11EdgeS005G039082P04AtanDown ^ 2)) = N3.frac (2685224554751127485181910462228475302698638712178478382993940843411909421947793580964777108198352516997559860810723222900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2685224554751127485181910462228475302698638712178478382993940843411909421947793580964777108198352516997559860810723222900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2685224554751127485181910462228475302698638712178478382993940843411909421947793580964777108198352516997559860810723222900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P04AtanP5 * (q11EdgeS005G039082P04AtanDown ^ 2)) = q11EdgeS005G039082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P04AtanDown ^ 2) 5 q11EdgeS005G039082P04AtanP5 q11EdgeS005G039082P04AtanP6 q11EdgeS005G039082P04AtanP5_exact hBridge19
def q11EdgeS005G039082P04AtanSeries : QI := ⟨((74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135 : Rat) / (693 * 2 ^ 520)), ((74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS005G039082P04AtanShifted : QI := ⟨((74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135 : Rat) / (693 * 2 ^ 520)), ((74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS005G039082P04AtanPositive : QI := ⟨((349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639 : Rat) / (66089630126953125 * 2 ^ 520)), ((349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS005G039082P04AtanValue : QI := ⟨((-1692784085251 : Rat) / 1099511627776), ((-1692784085249 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1947ad922c4cc183 : q11EdgeS005G039082P04AtanSeries.lo = N3.frac (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d85a22e3d45a2219 : q11EdgeS005G039082P04AtanSeries.hi = N3.frac (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanSeries_exact : atser q11EdgeS005G039082P04AtanRatio = q11EdgeS005G039082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082P04AtanRatio q11EdgeS005G039082P04AtanDown q11EdgeS005G039082P04AtanUp q11EdgeS005G039082P04AtanH0 q11EdgeS005G039082P04AtanP6 q11EdgeS005G039082P04AtanSeries
    q11EdgeS005G039082P04AtanDown_exact q11EdgeS005G039082P04AtanUp_exact q11EdgeS005G039082P04AtanH0_exact q11EdgeS005G039082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P04AtanDown = N3.frac (34335895945) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P04AtanUp = N3.frac (17167947973) (549755813888) := by simp only [q11EdgeS005G039082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P04AtanH0 = N3.frac (1788917794537734725411877647055916759544377159973912653995027137225929306690334568271400958219448378861838483293521155251793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0b05a557611c4de
  have hBridge7 : q11EdgeS005G039082P04AtanP6 = N3.frac (2685224554751127485181910462228475302698638712178478382993940843411909421947793580964777108198352516997559860810723222900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_75ff3a43de7fbc95
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34335895945 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (34335895945 : Int) * (1788917794537734725411877647055916759544377159973912653995027137225929306690334568271400958219448378861838483293521155251793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (61424095247406548907755378156383393452297319774698883802092040331240744630445320073403321820796272011899023693762963279381754722679385 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanH0) = N3.frac (61424095247406548907755378156383393452297319774698883802092040331240744630445320073403321820796272011899023693762963279381754722679385) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34335895945 : Int) * (2685224554751127485181910462228475302698638712178478382993940843411909421947793580964777108198352516997559860810723222900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (92199590900893668702635607027383780809462836514509038026911810364876860685764539618345519497216638444057059199705675921702853599853515625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanP6) = N3.frac (92199590900893668702635607027383780809462836514509038026911810364876860685764539618345519497216638444057059199705675921702853599853515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (92199590900893668702635607027383780809462836514509038026911810364876860685764539618345519497216638444057059199705675921702853599853515625 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7092276223145666823279662079029521600727910501116079848223985412682835437366503047565039961324356803389004553823513532438681046142578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanP6) / (13 : Rat)) = N3.frac (7092276223145666823279662079029521600727910501116079848223985412682835437366503047565039961324356803389004553823513532438681046142578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((61424095247406548907755378156383393452297319774698883802092040331240744630445320073403321820796272011899023693762963279381754722679385 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (7092276223145666823279662079029521600727910501116079848223985412682835437366503047565039961324356803389004553823513532438681046142578125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanH0) - ((q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanP6) / (13 : Rat))) = N3.frac (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((61424095247406548907755378156383393452297319774698883802092040331240744630445320073403321820796272011899023693762963279381754722679385 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (7092276223145666823279662079029521600727910501116079848223985412682835437366503047565039961324356803389004553823513532438681046142578125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (74257174691058010738173708094797308467649210430764911358240948887319261011941516735755262316652548393822230536556018127720857825737481756173040457397634022385 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanH0) + ((q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanP6) / (13 : Rat))) = N3.frac (74257174691058010738173708094797308467649210430764911358240948887319261011941516735755262316652548393822230536556018127720857825737481756173040457397634022385) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((17167947973 : Int) * 1099511627776 - (34335895945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P04AtanUp - q11EdgeS005G039082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((74257174691058010738173708094797308467649210430764911358240948887319261011941516735755262316652548393822230536556018127720857825737481756173040457397634022385 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanH0) + ((q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P04AtanUp - q11EdgeS005G039082P04AtanDown)) = N3.frac (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082P04AtanSeries.lo = N3.frac (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1947ad922c4cc183
  have hBridge52 : q11EdgeS005G039082P04AtanSeries.hi = N3.frac (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d85a22e3d45a2219
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanH0) - ((q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanP6) / (13 : Rat))) = q11EdgeS005G039082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanH0) + ((q11EdgeS005G039082P04AtanDown * q11EdgeS005G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P04AtanUp - q11EdgeS005G039082P04AtanDown)) = q11EdgeS005G039082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8e642311537a1092 : q11EdgeS005G039082P04AtanShifted.lo = N3.frac (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23c10aed0595fae2 : q11EdgeS005G039082P04AtanShifted.hi = N3.frac (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanShifted_exact : atanS q11EdgeS005G039082P04AtanReduced = q11EdgeS005G039082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082P04AtanReduced q11EdgeS005G039082P04AtanRatio q11EdgeS005G039082P04AtanIndex q11EdgeS005G039082P04AtanSeries q11EdgeS005G039082P04AtanShifted
    q11EdgeS005G039082P04AtanIndex_exact q11EdgeS005G039082P04AtanRatio_exact q11EdgeS005G039082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P04AtanSeries.lo = N3.frac (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1947ad922c4cc183
  have hBridge5 : q11EdgeS005G039082P04AtanSeries.hi = N3.frac (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d85a22e3d45a2219
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082P04AtanSeries.lo) = N3.frac (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082P04AtanSeries.hi) = N3.frac (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082P04AtanShifted.lo = N3.frac (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e642311537a1092
  have hBridge17 : q11EdgeS005G039082P04AtanShifted.hi = N3.frac (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23c10aed0595fae2
  have hInt18 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082P04AtanSeries.lo) = q11EdgeS005G039082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082P04AtanSeries.hi) = q11EdgeS005G039082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9a769b70666d984c : q11EdgeS005G039082P04AtanPositive.lo = N3.frac (349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d71fa558da46fe87 : q11EdgeS005G039082P04AtanPositive.hi = N3.frac (349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P04AtanPositive_exact : atanP q11EdgeS005G039082P04AtanMagnitude = q11EdgeS005G039082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082P04AtanMagnitude q11EdgeS005G039082P04AtanReduced q11EdgeS005G039082P04AtanShifted q11EdgeS005G039082P04AtanPositive
    q11EdgeS005G039082P04AtanReduced_exact q11EdgeS005G039082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P04AtanMagnitude = N3.frac (29876190474277107974223349) (932983100370150000000000) := by simp only [q11EdgeS005G039082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 932983100370150000000000 < (29876190474277107974223349 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082P04AtanShifted.lo = N3.frac (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e642311537a1092
  have hBridge24 : q11EdgeS005G039082P04AtanShifted.hi = N3.frac (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23c10aed0595fae2
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (74257174693221382483542690711144755347895874680648689871107773894864656784961899350757359891395920523245230472569778190987992615404027203318787239114893114353 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639 : Int) * 100000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P04AtanShifted.hi) = N3.frac (349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (74257174691058010728343813249517414250583598789229994419632064932772374342303072953776852400462575169897085150160459598223697514138092000213028527444020741135 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673 : Int) * 200000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P04AtanShifted.lo) = N3.frac (349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082P04AtanPositive.lo = N3.frac (349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a769b70666d984c
  have hBridge46 : q11EdgeS005G039082P04AtanPositive.hi = N3.frac (349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d71fa558da46fe87
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P04AtanShifted.hi) = q11EdgeS005G039082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P04AtanShifted.lo) = q11EdgeS005G039082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082P04AtanValue_exact : atanI q11EdgeS005G039082P04AtanArgument = q11EdgeS005G039082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082P04AtanArgument q11EdgeS005G039082P04AtanMagnitude q11EdgeS005G039082P04AtanPositive q11EdgeS005G039082P04AtanValue
    q11EdgeS005G039082P04AtanMagnitude_exact q11EdgeS005G039082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P04AtanArgument = N3.frac (-29876190474277107974223349) (932983100370150000000000) := by simp only [q11EdgeS005G039082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-29876190474277107974223349 : Int) * 1 < (0 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G039082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P04AtanPositive.lo = N3.frac (349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a769b70666d984c
  have hBridge10 : q11EdgeS005G039082P04AtanPositive.hi = N3.frac (349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d71fa558da46fe87
  have hBridge11 : (-q11EdgeS005G039082P04AtanPositive.hi) = N3.frac (-349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt13 : (-1692784085251 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (-349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 73957029132851141030758084108028860392531302412745763840901931199650555089583440557104781638449206146635438046369979225140600962375416264836428419140984699547811290915274752 rfl
  have hInt14 : (-349247099022062990616819043797138957807060879641975170986529221860207551367582924879747907899510122373802885800506600952780570310074201106801914792651012389960005723060432673 : Int) * 1099511627776 < ((-1692784085251 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152888939994351490561155961882123760856081991378038626070290160609411517001260506096305835759735951943921009163669933695798154916254441473759238542802772100452188709084725247 rfl
  have hBridge15 : (rdn (-q11EdgeS005G039082P04AtanPositive.hi)) = N3.frac (-1692784085251) 1099511627776 := root129_rdn_cert (-1692784085251 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G039082P04AtanPositive.lo) = N3.frac (-349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((-1692784085249 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (-349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 73957031410689226606553157278489213986497180073300715186488845545460082530764133547122955615940609203144901710929492742316764365081294561723448292934145107683634711558619135 rfl
  have hInt19 : (-349247099021856675407707626083229463175434901265030895206767430095033586002703818897919269722003696090572058478514176120506852338200757904816071844130315610840200911199932639 : Int) * 1099511627776 ≤ (-1692784085249 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152888937716513404985360888711663407262116113717483674724703246263601989560079813106287661782244548887411545499110420178621991513548563176872218669009611692316365288441380864 rfl
  have hBridge20 : (rup (-q11EdgeS005G039082P04AtanPositive.lo)) = N3.frac (-1692784085249) 1099511627776 := root129_rup_cert (-1692784085249 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P04AtanValue.lo = N3.frac (-1692784085251) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G039082P04AtanValue.hi = N3.frac (-1692784085249) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1692784085251 : Int) * 1099511627776 = (-1692784085251 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G039082P04AtanPositive.hi)) = q11EdgeS005G039082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1692784085249 : Int) * 1099511627776 = (-1692784085249 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G039082P04AtanPositive.lo)) = q11EdgeS005G039082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G039082P04 : EV := ⟨⟨((32679709317 : Rat) / 34359738368), ((1045750698147 : Rat) / 1099511627776)⟩, ⟨((-115535281257 : Rat) / 1099511627776), ((-231070562511 : Rat) / 2199023255552)⟩, ⟨((-1692784085251 : Rat) / 1099511627776), ((-1692784085249 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G039082P04AtU_exact : edge q11EdgeS005G039082P04U q11EdgeS005G039082Y = q11EdgeS005G039082P04 := by
  refine q11Edge082_exact q11EdgeS005G039082P04U q11EdgeS005G039082Y q11EdgeS005G039082P04LogArgument q11EdgeS005G039082P04AtanArgument q11EdgeS005G039082P04LogValue q11EdgeS005G039082P04AtanValue q11EdgeS005G039082P04
    q11EdgeS005G039082P04LogArgument_exact q11EdgeS005G039082P04AtanArgument_exact q11EdgeS005G039082P04LogValue_exact q11EdgeS005G039082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P04U = N3.frac (-29876190474277107974223349) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-29876190474277107974223349 : Int) * 1 < (0 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G039082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082P04LogValue.lo = N3.frac (-115535281257) (549755813888) := by simp only [q11EdgeS005G039082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082P04LogValue.hi = N3.frac (-231070562511) (1099511627776) := by simp only [q11EdgeS005G039082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-115535281257 : Int) * (1099511627776 : Int) = (-115535281257 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.lo) = N3.frac (-115535281257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-231070562511 : Int) * (2199023255552 : Int) = (-231070562511 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.hi) = N3.frac (-231070562511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082P04AtanValue.lo = N3.frac (-1692784085251) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082P04AtanValue.hi = N3.frac (-1692784085249) (1099511627776) := by simp only [q11EdgeS005G039082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-231070562511 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2430093818063 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2430093818063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-29876190474277107974223349 : Int) * (-2430093818063 : Int) * (73013272333383934800337756739338240000 : Int) = (72601945778813488106958121558532552987 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.hi) - (1 : Rat))) = N3.frac (72601945778813488106958121558532552987) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (-1692784085251 : Int) * (57041619010456199062763872452608 : Int) = (-2467717100179259823836965078125 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082P04AtanValue.lo) = N3.frac (-2467717100179259823836965078125) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((72601945778813488106958121558532552987 : Int) * 57041619010456199062763872452608 + (-2467717100179259823836965078125 : Int) * 73013272333383934800337756739338240000) * (73013272333383934800337756739338240000 : Int) = (69443267890584035532446806258532552987 : Int) * 73013272333383934800337756739338240000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P04AtanValue.lo)) = N3.frac (69443267890584035532446806258532552987) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-115535281257 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1215046909033 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1215046909033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-29876190474277107974223349 : Int) * (-1215046909033 : Int) * (36506636166691967400168878369669120000 : Int) = (36300972889451558339190476441227611517 : Int) * 33202592173158307014245000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.lo) - (1 : Rat))) = N3.frac (36300972889451558339190476441227611517) (36506636166691967400168878369669120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (-1692784085249 : Int) * (57041619010456199062763872452608 : Int) = (-2467717100176344251648308359375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082P04AtanValue.hi) = N3.frac (-2467717100176344251648308359375) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((36300972889451558339190476441227611517 : Int) * 57041619010456199062763872452608 + (-2467717100176344251648308359375 : Int) * 36506636166691967400168878369669120000) * (36506636166691967400168878369669120000 : Int) = (34721633945338698018135559091227611517 : Int) * 36506636166691967400168878369669120000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P04AtanValue.hi)) = N3.frac (34721633945338698018135559091227611517) (36506636166691967400168878369669120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (73013272333383934800337756739338240000 : Nat) := by decide +kernel
  have hInt79 : (1045750698144 : Int) * 73013272333383934800337756739338240000 ≤ (69443267890584035532446806258532552987 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (69443267890584035532446806258532552987 : Int) * 1099511627776 < ((1045750698144 : Int)+1) * 73013272333383934800337756739338240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P04AtanValue.lo))) = N3.frac (1045750698144) 1099511627776 := root129_rdn_cert (1045750698144 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (36506636166691967400168878369669120000 : Nat) := by decide +kernel
  have hInt83 : ((1045750698147 : Int)-1) * 36506636166691967400168878369669120000 < (34721633945338698018135559091227611517 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (34721633945338698018135559091227611517 : Int) * 1099511627776 ≤ (1045750698147 : Int) * 36506636166691967400168878369669120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P04AtanValue.hi))) = N3.frac (1045750698147) 1099511627776 := root129_rup_cert (1045750698147 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082P04.g.lo = N3.frac (32679709317) (34359738368) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1045750698144 : Int) * 34359738368 = (32679709317 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P04AtanValue.lo))) = q11EdgeS005G039082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082P04.g.hi = N3.frac (1045750698147) (1099511627776) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1045750698147 : Int) * 1099511627776 = (1045750698147 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P04AtanValue.hi))) = q11EdgeS005G039082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082P04.l.lo = N3.frac (-115535281257) (1099511627776) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-115535281257 : Int) * 1099511627776 = (-115535281257 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.lo) = q11EdgeS005G039082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082P04.l.hi = N3.frac (-231070562511) (2199023255552) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-231070562511 : Int) * 2199023255552 = (-231070562511 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P04LogValue.hi) = q11EdgeS005G039082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082P04.a.lo = N3.frac (-1692784085251) (1099511627776) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1692784085251 : Int) * 1099511627776 = (-1692784085251 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082P04AtanValue.lo = q11EdgeS005G039082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082P04.a.hi = N3.frac (-1692784085249) (1099511627776) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1692784085249 : Int) * 1099511627776 = (-1692784085249 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082P04AtanValue.hi = q11EdgeS005G039082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082P04_exact : edge (q11EdgeS005G039082X - pinnedEdge 4) q11EdgeS005G039082Y = q11EdgeS005G039082P04 := by
  rw [q11EdgeS005G039082P04U_exact]
  exact q11EdgeS005G039082P04AtU_exact

end Li2Lean.P0.Q11Data
end
