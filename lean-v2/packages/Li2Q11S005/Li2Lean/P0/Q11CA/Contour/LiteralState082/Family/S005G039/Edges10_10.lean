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

def q11EdgeS005G039082F01U : Rat := ((44829641915329082807827901 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082F01LogArgument : Rat := ((2010567251722206493484790428069048725219681634065801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082F01AtanArgument : Rat := ((44829641915329082807827901 : Rat) / 932983100370150000000000)
theorem q11EdgeS005G039082F01U_exact : q11EdgeS005G039082X + frequencyEdge 1 = q11EdgeS005G039082F01U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 2 + (3 : Int) * 33202592173158307014245000) * (33202592173158307014245000 : Int) = (44829641915329082807827901 : Int) * 33202592173158307014245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X + frequencyEdge 1) = N3.frac (44829641915329082807827901) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082F01U = N3.frac (44829641915329082807827901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (44829641915329082807827901 : Int) * 33202592173158307014245000 = (44829641915329082807827901 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X + frequencyEdge 1) = q11EdgeS005G039082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082F01LogArgument_exact : q11EdgeS005G039082F01U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082F01LogArgument := by
  have hBridge1 : q11EdgeS005G039082F01U = N3.frac (44829641915329082807827901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (44829641915329082807827901 : Int) * (44829641915329082807827901 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (2009696794256630196095723417046548725219681634065801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F01U * q11EdgeS005G039082F01U) = N3.frac (2009696794256630196095723417046548725219681634065801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01U ^ 2) = (q11EdgeS005G039082F01U * q11EdgeS005G039082F01U) := pow_two q11EdgeS005G039082F01U
  have hBridge8 : (q11EdgeS005G039082F01U ^ 2) = N3.frac (2009696794256630196095723417046548725219681634065801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2009696794256630196095723417046548725219681634065801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (2010567251722206493484790428069048725219681634065801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082F01U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (2010567251722206493484790428069048725219681634065801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082F01LogArgument = N3.frac (2010567251722206493484790428069048725219681634065801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2010567251722206493484790428069048725219681634065801 : Int) * 1102412127017073268393229134119529166632920025000000 = (2010567251722206493484790428069048725219681634065801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082F01U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082F01AtanArgument_exact : q11EdgeS005G039082F01U / q11EdgeS005G039082Y = q11EdgeS005G039082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G039082F01U = N3.frac (44829641915329082807827901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (44829641915329082807827901 : Int) * 6640518434631661402849 * (932983100370150000000000 : Int) = (44829641915329082807827901 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F01U / q11EdgeS005G039082Y) = N3.frac (44829641915329082807827901) (932983100370150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082F01AtanArgument = N3.frac (44829641915329082807827901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (44829641915329082807827901 : Int) * 932983100370150000000000 = (44829641915329082807827901 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082F01U / q11EdgeS005G039082Y) = q11EdgeS005G039082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082F01LogK : Int := 1
def q11EdgeS005G039082F01LogDown : Rat := ((501319338185 : Rat) / 549755813888)
def q11EdgeS005G039082F01LogUp : Rat := ((1002638676371 : Rat) / 1099511627776)
def q11EdgeS005G039082F01LogY : Rat := ((-48436475703 : Rat) / 1051075152073)
theorem q11EdgeS005G039082F01LogK_exact : logRed q11EdgeS005G039082F01LogArgument = q11EdgeS005G039082F01LogK := by
  have hBridge1 : q11EdgeS005G039082F01LogArgument = N3.frac (2010567251722206493484790428069048725219681634065801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (163618730391416559371846907404818287222202133574201 : Int) * 2010567251722206493484790428069048725219681634065801 + (-298406061609164689945878154491873077285387583956630 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082F01LogArgument.num = (2010567251722206493484790428069048725219681634065801 : Int) ∧ q11EdgeS005G039082F01LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (163618730391416559371846907404818287222202133574201) (-298406061609164689945878154491873077285387583956630) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 170 ≤ 2010567251722206493484790428069048725219681634065801 := by decide +kernel
  have hInt6 : (2010567251722206493484790428069048725219681634065801 : Nat) < 2 ^ (170 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2010567251722206493484790428069048725219681634065801 = 170 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 169 ≤ 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hInt9 : (1102412127017073268393229134119529166632920025000000 : Nat) < 2 ^ (169 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1102412127017073268393229134119529166632920025000000 = 169 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2204824254034146536786458268239058333265840050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2010567251722206493484790428069048725219681634065801 : Int) * 1 * (2204824254034146536786458268239058333265840050000000 : Int) = (2010567251722206493484790428069048725219681634065801 : Int) * 1102412127017073268393229134119529166632920025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F01LogArgument / pow2z (1 : Int)) = N3.frac (2010567251722206493484790428069048725219681634065801) (2204824254034146536786458268239058333265840050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2204824254034146536786458268239058333265840050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2010567251722206493484790428069048725219681634065801 : Int) * 3 ≤ (4 : Int) * 2204824254034146536786458268239058333265840050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G039082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2204824254034146536786458268239058333265840050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2204824254034146536786458268239058333265840050000000 ≤ (2010567251722206493484790428069048725219681634065801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (170 : Int) - 169 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2010567251722206493484790428069048725219681634065801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G039082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G039082F01LogDown_exact : rdn (q11EdgeS005G039082F01LogArgument / pow2z q11EdgeS005G039082F01LogK) = q11EdgeS005G039082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G039082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F01LogArgument = N3.frac (2010567251722206493484790428069048725219681634065801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2204824254034146536786458268239058333265840050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2010567251722206493484790428069048725219681634065801 : Int) * 1 * (2204824254034146536786458268239058333265840050000000 : Int) = (2010567251722206493484790428069048725219681634065801 : Int) * 1102412127017073268393229134119529166632920025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F01LogArgument / pow2z q11EdgeS005G039082F01LogK) = N3.frac (2010567251722206493484790428069048725219681634065801) (2204824254034146536786458268239058333265840050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2204824254034146536786458268239058333265840050000000 : Nat) := by decide +kernel
  have hInt17 : (1002638676370 : Int) * 2204824254034146536786458268239058333265840050000000 ≤ (2010567251722206493484790428069048725219681634065801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2010567251722206493484790428069048725219681634065801 : Int) * 1099511627776 < ((1002638676370 : Int)+1) * 2204824254034146536786458268239058333265840050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G039082F01LogArgument / pow2z q11EdgeS005G039082F01LogK)) = N3.frac (1002638676370) 1099511627776 := root129_rdn_cert (1002638676370 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082F01LogDown = N3.frac (501319338185) (549755813888) := by simp only [q11EdgeS005G039082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1002638676370 : Int) * 549755813888 = (501319338185 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G039082F01LogArgument / pow2z q11EdgeS005G039082F01LogK)) = q11EdgeS005G039082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082F01LogUp_exact : rup (q11EdgeS005G039082F01LogArgument / pow2z q11EdgeS005G039082F01LogK) = q11EdgeS005G039082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G039082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F01LogArgument = N3.frac (2010567251722206493484790428069048725219681634065801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2204824254034146536786458268239058333265840050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2010567251722206493484790428069048725219681634065801 : Int) * 1 * (2204824254034146536786458268239058333265840050000000 : Int) = (2010567251722206493484790428069048725219681634065801 : Int) * 1102412127017073268393229134119529166632920025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F01LogArgument / pow2z q11EdgeS005G039082F01LogK) = N3.frac (2010567251722206493484790428069048725219681634065801) (2204824254034146536786458268239058333265840050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2204824254034146536786458268239058333265840050000000 : Nat) := by decide +kernel
  have hInt17 : ((1002638676371 : Int)-1) * 2204824254034146536786458268239058333265840050000000 < (2010567251722206493484790428069048725219681634065801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2010567251722206493484790428069048725219681634065801 : Int) * 1099511627776 ≤ (1002638676371 : Int) * 2204824254034146536786458268239058333265840050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G039082F01LogArgument / pow2z q11EdgeS005G039082F01LogK)) = N3.frac (1002638676371) 1099511627776 := root129_rup_cert (1002638676371 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082F01LogUp = N3.frac (1002638676371) (1099511627776) := by simp only [q11EdgeS005G039082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1002638676371 : Int) * 1099511627776 = (1002638676371 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G039082F01LogArgument / pow2z q11EdgeS005G039082F01LogK)) = q11EdgeS005G039082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082F01LogY_exact : logCoordinate q11EdgeS005G039082F01LogDown = q11EdgeS005G039082F01LogY := by
  have hBridge1 : q11EdgeS005G039082F01LogDown = N3.frac (501319338185) (549755813888) := by simp only [q11EdgeS005G039082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((501319338185 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-48436475703 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082F01LogDown - (1 : Rat)) = N3.frac (-48436475703) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((501319338185 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1051075152073 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082F01LogDown + (1 : Rat)) = N3.frac (1051075152073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-48436475703 : Int) * 549755813888 * (1051075152073 : Int) = (-48436475703 : Int) * 549755813888 * (1051075152073 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082F01LogDown - (1 : Rat)) / (q11EdgeS005G039082F01LogDown + (1 : Rat))) = N3.frac (-48436475703) (1051075152073) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082F01LogDown = ((q11EdgeS005G039082F01LogDown - (1 : Rat)) / (q11EdgeS005G039082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082F01LogDown = N3.frac (-48436475703) (1051075152073) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-48436475703 : Int) * 1051075152073 = (-48436475703 : Int) * 1051075152073 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082F01LogDown = q11EdgeS005G039082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082F01LogH0 : Rat := ((8234086146822477451737849756269502064702879360003133844325233941780687329645216388391429323110064782834881403293750129404 : Rat) / 8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245)
def q11EdgeS005G039082F01LogH1 : Rat := ((7457512891859811602096095144069578107024905234695667519329938748514929464892963520809764881095653 : Rat) / 22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215)
def q11EdgeS005G039082F01LogH2 : Rat := ((1350398586997455214949248094542761526448500003906956284813549020679878624 : Rat) / 6741749630151809883565735806412297215493797020565454151074522942185211445)
def q11EdgeS005G039082F01LogH3 : Rat := ((1222511792239516873359490680027634257960183368741 : Rat) / 8543446754623007032599934647350179001910627139687)
def q11EdgeS005G039082F01LogH4 : Rat := ((1106678505269529692933500 : Rat) / 9942830777747520685775961)
def q11EdgeS005G039082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082F01LogP1 : Rat := ((2346092178527309344209 : Rat) / 1104758975305280076197329)
def q11EdgeS005G039082F01LogP2 : Rat := ((5504148510147016339948144138894125641835681 : Rat) / 1220492393517572433228562092478597000272946734241)
def q11EdgeS005G039082F01LogP3 : Rat := ((12913239769108657606505097458272117033406789158082042163046921329 : Rat) / 1348349926030361976713147161282459443098759404113090830214904588437042289)
def q11EdgeS005G039082F01LogP4 : Rat := ((30295650821753619636964075882930417680713335511027317137067155662164024501291404733761 : Rat) / 1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081)
def q11EdgeS005G039082F01LogP5 : Rat := ((71076389436310619040672371218081048148514209107106229175239414247142977653288748458077033525225911152140049 : Rat) / 1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649)
def q11EdgeS005G039082F01LogP6 : Rat := ((166751761334489416812063761674212055996701892330642669725091062190618257187239783731119320996523236314349719587646190865115126241 : Rat) / 1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521)
theorem q11EdgeS005G039082F01LogH6_exact : hsum (q11EdgeS005G039082F01LogY ^ 2) 6 0 = q11EdgeS005G039082F01LogH6 := by
  have hBridge1 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge8 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082F01LogH5_exact : hsum (q11EdgeS005G039082F01LogY ^ 2) 5 1 = q11EdgeS005G039082F01LogH5 := by
  have hBridge1 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge8 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2346092178527309344209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1104758975305280076197329 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH6)) = q11EdgeS005G039082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 5 0 q11EdgeS005G039082F01LogH6 q11EdgeS005G039082F01LogH5 q11EdgeS005G039082F01LogH6_exact hBridge32
theorem q11EdgeS005G039082F01LogH4_exact : hsum (q11EdgeS005G039082F01LogY ^ 2) 4 2 = q11EdgeS005G039082F01LogH4 := by
  have hBridge1 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge8 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F01LogH4 = N3.frac (1106678505269529692933500) (9942830777747520685775961) := by simp only [q11EdgeS005G039082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2346092178527309344209 : Int) * (1 : Int) * (1104758975305280076197329 : Int) = (213281107138846304019 : Int) * 1104758975305280076197329 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH5) = N3.frac (213281107138846304019) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9942830777747520685775961 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1104758975305280076197329 + (213281107138846304019 : Int) * 9) * (9942830777747520685775961 : Int) = (1106678505269529692933500 : Int) * 9 * 1104758975305280076197329 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH5)) = N3.frac (1106678505269529692933500) (9942830777747520685775961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9942830777747520685775961 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9942830777747520685775961 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1106678505269529692933500 : Int) * 9942830777747520685775961 = (1106678505269529692933500 : Int) * 9942830777747520685775961 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH5)) = q11EdgeS005G039082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 4 1 q11EdgeS005G039082F01LogH5 q11EdgeS005G039082F01LogH4 q11EdgeS005G039082F01LogH5_exact hBridge32
theorem q11EdgeS005G039082F01LogH3_exact : hsum (q11EdgeS005G039082F01LogY ^ 2) 3 3 = q11EdgeS005G039082F01LogH3 := by
  have hBridge1 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge8 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F01LogH3 = N3.frac (1222511792239516873359490680027634257960183368741) (8543446754623007032599934647350179001910627139687) := by simp only [q11EdgeS005G039082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F01LogH4 = N3.frac (1106678505269529692933500) (9942830777747520685775961) := by simp only [q11EdgeS005G039082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9942830777747520685775961 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1220492393517572433228562092478597000272946734241 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2346092178527309344209 : Int) * (1106678505269529692933500 : Int) * (1220492393517572433228562092478597000272946734241 : Int) = (288485531706348590132655364148179669605233500 : Int) * 1104758975305280076197329 * 9942830777747520685775961 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH4) = N3.frac (288485531706348590132655364148179669605233500) (1220492393517572433228562092478597000272946734241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1220492393517572433228562092478597000272946734241 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8543446754623007032599934647350179001910627139687 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1220492393517572433228562092478597000272946734241 + (288485531706348590132655364148179669605233500 : Int) * 7) * (8543446754623007032599934647350179001910627139687 : Int) = (1222511792239516873359490680027634257960183368741 : Int) * 7 * 1220492393517572433228562092478597000272946734241 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH4)) = N3.frac (1222511792239516873359490680027634257960183368741) (8543446754623007032599934647350179001910627139687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8543446754623007032599934647350179001910627139687 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8543446754623007032599934647350179001910627139687 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1222511792239516873359490680027634257960183368741 : Int) * 8543446754623007032599934647350179001910627139687 = (1222511792239516873359490680027634257960183368741 : Int) * 8543446754623007032599934647350179001910627139687 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH4)) = q11EdgeS005G039082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 3 2 q11EdgeS005G039082F01LogH4 q11EdgeS005G039082F01LogH3 q11EdgeS005G039082F01LogH4_exact hBridge32
theorem q11EdgeS005G039082F01LogH2_exact : hsum (q11EdgeS005G039082F01LogY ^ 2) 2 4 = q11EdgeS005G039082F01LogH2 := by
  have hBridge1 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge8 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F01LogH2 = N3.frac (1350398586997455214949248094542761526448500003906956284813549020679878624) (6741749630151809883565735806412297215493797020565454151074522942185211445) := by simp only [q11EdgeS005G039082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F01LogH3 = N3.frac (1222511792239516873359490680027634257960183368741) (8543446754623007032599934647350179001910627139687) := by simp only [q11EdgeS005G039082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8543446754623007032599934647350179001910627139687 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1348349926030361976713147161282459443098759404113090830214904588437042289 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2346092178527309344209 : Int) * (1222511792239516873359490680027634257960183368741 : Int) * (1348349926030361976713147161282459443098759404113090830214904588437042289 : Int) = (409732193418647647220186652060416669948119958773090919728886448567267 : Int) * 1104758975305280076197329 * 8543446754623007032599934647350179001910627139687 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH3) = N3.frac (409732193418647647220186652060416669948119958773090919728886448567267) (1348349926030361976713147161282459443098759404113090830214904588437042289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1348349926030361976713147161282459443098759404113090830214904588437042289 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6741749630151809883565735806412297215493797020565454151074522942185211445 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1348349926030361976713147161282459443098759404113090830214904588437042289 + (409732193418647647220186652060416669948119958773090919728886448567267 : Int) * 5) * (6741749630151809883565735806412297215493797020565454151074522942185211445 : Int) = (1350398586997455214949248094542761526448500003906956284813549020679878624 : Int) * 5 * 1348349926030361976713147161282459443098759404113090830214904588437042289 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH3)) = N3.frac (1350398586997455214949248094542761526448500003906956284813549020679878624) (6741749630151809883565735806412297215493797020565454151074522942185211445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6741749630151809883565735806412297215493797020565454151074522942185211445 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6741749630151809883565735806412297215493797020565454151074522942185211445 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1350398586997455214949248094542761526448500003906956284813549020679878624 : Int) * 6741749630151809883565735806412297215493797020565454151074522942185211445 = (1350398586997455214949248094542761526448500003906956284813549020679878624 : Int) * 6741749630151809883565735806412297215493797020565454151074522942185211445 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH3)) = q11EdgeS005G039082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 2 3 q11EdgeS005G039082F01LogH3 q11EdgeS005G039082F01LogH2 q11EdgeS005G039082F01LogH3_exact hBridge32
theorem q11EdgeS005G039082F01LogH1_exact : hsum (q11EdgeS005G039082F01LogY ^ 2) 1 5 = q11EdgeS005G039082F01LogH1 := by
  have hBridge1 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge8 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F01LogH1 = N3.frac (7457512891859811602096095144069578107024905234695667519329938748514929464892963520809764881095653) (22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215) := by simp only [q11EdgeS005G039082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F01LogH2 = N3.frac (1350398586997455214949248094542761526448500003906956284813549020679878624) (6741749630151809883565735806412297215493797020565454151074522942185211445) := by simp only [q11EdgeS005G039082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6741749630151809883565735806412297215493797020565454151074522942185211445 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7448008413171264422159010760173573369675891777522011977553555992708224803767898368664135409230405 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2346092178527309344209 : Int) * (1350398586997455214949248094542761526448500003906956284813549020679878624 : Int) * (7448008413171264422159010760173573369675891777522011977553555992708224803767898368664135409230405 : Int) = (3168159562849059979028127965334912449671152391218513925460918602234887041688384048543157288416 : Int) * 1104758975305280076197329 * 6741749630151809883565735806412297215493797020565454151074522942185211445 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH2) = N3.frac (3168159562849059979028127965334912449671152391218513925460918602234887041688384048543157288416) (7448008413171264422159010760173573369675891777522011977553555992708224803767898368664135409230405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7448008413171264422159010760173573369675891777522011977553555992708224803767898368664135409230405 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7448008413171264422159010760173573369675891777522011977553555992708224803767898368664135409230405 + (3168159562849059979028127965334912449671152391218513925460918602234887041688384048543157288416 : Int) * 3) * (22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215 : Int) = (7457512891859811602096095144069578107024905234695667519329938748514929464892963520809764881095653 : Int) * 3 * 7448008413171264422159010760173573369675891777522011977553555992708224803767898368664135409230405 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH2)) = N3.frac (7457512891859811602096095144069578107024905234695667519329938748514929464892963520809764881095653) (22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7457512891859811602096095144069578107024905234695667519329938748514929464892963520809764881095653 : Int) * 22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215 = (7457512891859811602096095144069578107024905234695667519329938748514929464892963520809764881095653 : Int) * 22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH2)) = q11EdgeS005G039082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 1 4 q11EdgeS005G039082F01LogH2 q11EdgeS005G039082F01LogH1 q11EdgeS005G039082F01LogH2_exact hBridge32
theorem q11EdgeS005G039082F01LogH0_exact : hsum (q11EdgeS005G039082F01LogY ^ 2) 0 6 = q11EdgeS005G039082F01LogH0 := by
  have hBridge1 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge8 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F01LogH0 = N3.frac (8234086146822477451737849756269502064702879360003133844325233941780687329645216388391429323110064782834881403293750129404) (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245) := by simp only [q11EdgeS005G039082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F01LogH1 = N3.frac (7457512891859811602096095144069578107024905234695667519329938748514929464892963520809764881095653) (22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215) := by simp only [q11EdgeS005G039082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2346092178527309344209 : Int) * (7457512891859811602096095144069578107024905234695667519329938748514929464892963520809764881095653 : Int) * (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 : Int) = (5832004222286293368222685870703000621623391876464455390975458924140452322128884317396576498698122805732087214943541159 : Int) * 1104758975305280076197329 * 22344025239513793266477032280520720109027675332566035932660667978124674411303695105992406227691215 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH1) = N3.frac (5832004222286293368222685870703000621623391876464455390975458924140452322128884317396576498698122805732087214943541159) (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 + (5832004222286293368222685870703000621623391876464455390975458924140452322128884317396576498698122805732087214943541159 : Int) * 1) * (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 : Int) = (8234086146822477451737849756269502064702879360003133844325233941780687329645216388391429323110064782834881403293750129404 : Int) * 1 * 8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH1)) = N3.frac (8234086146822477451737849756269502064702879360003133844325233941780687329645216388391429323110064782834881403293750129404) (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8234086146822477451737849756269502064702879360003133844325233941780687329645216388391429323110064782834881403293750129404 : Int) * 8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 = (8234086146822477451737849756269502064702879360003133844325233941780687329645216388391429323110064782834881403293750129404 : Int) * 8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082F01LogY ^ 2) * q11EdgeS005G039082F01LogH1)) = q11EdgeS005G039082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 0 5 q11EdgeS005G039082F01LogH1 q11EdgeS005G039082F01LogH0 q11EdgeS005G039082F01LogH1_exact hBridge32
theorem q11EdgeS005G039082F01LogP0_exact : (q11EdgeS005G039082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082F01LogP0 := by
  have hBridge1 : q11EdgeS005G039082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082F01LogP1_exact : (q11EdgeS005G039082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082F01LogP1 := by
  have hBridge1 : q11EdgeS005G039082F01LogP1 = N3.frac (2346092178527309344209) (1104758975305280076197329) := by simp only [q11EdgeS005G039082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge10 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2346092178527309344209 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1 * 1104758975305280076197329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F01LogP0 * (q11EdgeS005G039082F01LogY ^ 2)) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2346092178527309344209 : Int) * 1104758975305280076197329 = (2346092178527309344209 : Int) * 1104758975305280076197329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F01LogP0 * (q11EdgeS005G039082F01LogY ^ 2)) = q11EdgeS005G039082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 0 q11EdgeS005G039082F01LogP0 q11EdgeS005G039082F01LogP1 q11EdgeS005G039082F01LogP0_exact hBridge19
theorem q11EdgeS005G039082F01LogP2_exact : (q11EdgeS005G039082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082F01LogP2 := by
  have hBridge1 : q11EdgeS005G039082F01LogP2 = N3.frac (5504148510147016339948144138894125641835681) (1220492393517572433228562092478597000272946734241) := by simp only [q11EdgeS005G039082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F01LogP1 = N3.frac (2346092178527309344209) (1104758975305280076197329) := by simp only [q11EdgeS005G039082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge10 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge9.trans hBridge8
  have hInt11 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1220492393517572433228562092478597000272946734241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2346092178527309344209 : Int) * (2346092178527309344209 : Int) * (1220492393517572433228562092478597000272946734241 : Int) = (5504148510147016339948144138894125641835681 : Int) * 1104758975305280076197329 * 1104758975305280076197329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F01LogP1 * (q11EdgeS005G039082F01LogY ^ 2)) = N3.frac (5504148510147016339948144138894125641835681) (1220492393517572433228562092478597000272946734241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1220492393517572433228562092478597000272946734241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1220492393517572433228562092478597000272946734241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5504148510147016339948144138894125641835681 : Int) * 1220492393517572433228562092478597000272946734241 = (5504148510147016339948144138894125641835681 : Int) * 1220492393517572433228562092478597000272946734241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F01LogP1 * (q11EdgeS005G039082F01LogY ^ 2)) = q11EdgeS005G039082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 1 q11EdgeS005G039082F01LogP1 q11EdgeS005G039082F01LogP2 q11EdgeS005G039082F01LogP1_exact hBridge19
theorem q11EdgeS005G039082F01LogP3_exact : (q11EdgeS005G039082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082F01LogP3 := by
  have hBridge1 : q11EdgeS005G039082F01LogP3 = N3.frac (12913239769108657606505097458272117033406789158082042163046921329) (1348349926030361976713147161282459443098759404113090830214904588437042289) := by simp only [q11EdgeS005G039082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F01LogP2 = N3.frac (5504148510147016339948144138894125641835681) (1220492393517572433228562092478597000272946734241) := by simp only [q11EdgeS005G039082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge10 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge9.trans hBridge8
  have hInt11 : (1220492393517572433228562092478597000272946734241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1348349926030361976713147161282459443098759404113090830214904588437042289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5504148510147016339948144138894125641835681 : Int) * (2346092178527309344209 : Int) * (1348349926030361976713147161282459443098759404113090830214904588437042289 : Int) = (12913239769108657606505097458272117033406789158082042163046921329 : Int) * 1220492393517572433228562092478597000272946734241 * 1104758975305280076197329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F01LogP2 * (q11EdgeS005G039082F01LogY ^ 2)) = N3.frac (12913239769108657606505097458272117033406789158082042163046921329) (1348349926030361976713147161282459443098759404113090830214904588437042289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1348349926030361976713147161282459443098759404113090830214904588437042289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1348349926030361976713147161282459443098759404113090830214904588437042289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12913239769108657606505097458272117033406789158082042163046921329 : Int) * 1348349926030361976713147161282459443098759404113090830214904588437042289 = (12913239769108657606505097458272117033406789158082042163046921329 : Int) * 1348349926030361976713147161282459443098759404113090830214904588437042289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F01LogP2 * (q11EdgeS005G039082F01LogY ^ 2)) = q11EdgeS005G039082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 2 q11EdgeS005G039082F01LogP2 q11EdgeS005G039082F01LogP3 q11EdgeS005G039082F01LogP2_exact hBridge19
theorem q11EdgeS005G039082F01LogP4_exact : (q11EdgeS005G039082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082F01LogP4 := by
  have hBridge1 : q11EdgeS005G039082F01LogP4 = N3.frac (30295650821753619636964075882930417680713335511027317137067155662164024501291404733761) (1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081) := by simp only [q11EdgeS005G039082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F01LogP3 = N3.frac (12913239769108657606505097458272117033406789158082042163046921329) (1348349926030361976713147161282459443098759404113090830214904588437042289) := by simp only [q11EdgeS005G039082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge10 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge9.trans hBridge8
  have hInt11 : (1348349926030361976713147161282459443098759404113090830214904588437042289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12913239769108657606505097458272117033406789158082042163046921329 : Int) * (2346092178527309344209 : Int) * (1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081 : Int) = (30295650821753619636964075882930417680713335511027317137067155662164024501291404733761 : Int) * 1348349926030361976713147161282459443098759404113090830214904588437042289 * 1104758975305280076197329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F01LogP3 * (q11EdgeS005G039082F01LogY ^ 2)) = N3.frac (30295650821753619636964075882930417680713335511027317137067155662164024501291404733761) (1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30295650821753619636964075882930417680713335511027317137067155662164024501291404733761 : Int) * 1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081 = (30295650821753619636964075882930417680713335511027317137067155662164024501291404733761 : Int) * 1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F01LogP3 * (q11EdgeS005G039082F01LogY ^ 2)) = q11EdgeS005G039082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 3 q11EdgeS005G039082F01LogP3 q11EdgeS005G039082F01LogP4 q11EdgeS005G039082F01LogP3_exact hBridge19
theorem q11EdgeS005G039082F01LogP5_exact : (q11EdgeS005G039082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082F01LogP5 := by
  have hBridge1 : q11EdgeS005G039082F01LogP5 = N3.frac (71076389436310619040672371218081048148514209107106229175239414247142977653288748458077033525225911152140049) (1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649) := by simp only [q11EdgeS005G039082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F01LogP4 = N3.frac (30295650821753619636964075882930417680713335511027317137067155662164024501291404733761) (1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081) := by simp only [q11EdgeS005G039082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge10 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge9.trans hBridge8
  have hInt11 : (1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30295650821753619636964075882930417680713335511027317137067155662164024501291404733761 : Int) * (2346092178527309344209 : Int) * (1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649 : Int) = (71076389436310619040672371218081048148514209107106229175239414247142977653288748458077033525225911152140049 : Int) * 1489601682634252884431802152034714673935178355504402395510711198541644960753579673732827081846081 * 1104758975305280076197329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F01LogP4 * (q11EdgeS005G039082F01LogY ^ 2)) = N3.frac (71076389436310619040672371218081048148514209107106229175239414247142977653288748458077033525225911152140049) (1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (71076389436310619040672371218081048148514209107106229175239414247142977653288748458077033525225911152140049 : Int) * 1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649 = (71076389436310619040672371218081048148514209107106229175239414247142977653288748458077033525225911152140049 : Int) * 1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F01LogP4 * (q11EdgeS005G039082F01LogY ^ 2)) = q11EdgeS005G039082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 4 q11EdgeS005G039082F01LogP4 q11EdgeS005G039082F01LogP5 q11EdgeS005G039082F01LogP4_exact hBridge19
theorem q11EdgeS005G039082F01LogP6_exact : (q11EdgeS005G039082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082F01LogP6 := by
  have hBridge1 : q11EdgeS005G039082F01LogP6 = N3.frac (166751761334489416812063761674212055996701892330642669725091062190618257187239783731119320996523236314349719587646190865115126241) (1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521) := by simp only [q11EdgeS005G039082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F01LogP5 = N3.frac (71076389436310619040672371218081048148514209107106229175239414247142977653288748458077033525225911152140049) (1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649) := by simp only [q11EdgeS005G039082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge10 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge9.trans hBridge8
  have hInt11 : (1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (71076389436310619040672371218081048148514209107106229175239414247142977653288748458077033525225911152140049 : Int) * (2346092178527309344209 : Int) * (1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521 : Int) = (166751761334489416812063761674212055996701892330642669725091062190618257187239783731119320996523236314349719587646190865115126241 : Int) * 1645650828520038231673925414079759812816251193625333877786851696571309375464617500814806549322273332005829863215761317649 * 1104758975305280076197329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F01LogP5 * (q11EdgeS005G039082F01LogY ^ 2)) = N3.frac (166751761334489416812063761674212055996701892330642669725091062190618257187239783731119320996523236314349719587646190865115126241) (1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (166751761334489416812063761674212055996701892330642669725091062190618257187239783731119320996523236314349719587646190865115126241 : Int) * 1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521 = (166751761334489416812063761674212055996701892330642669725091062190618257187239783731119320996523236314349719587646190865115126241 : Int) * 1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F01LogP5 * (q11EdgeS005G039082F01LogY ^ 2)) = q11EdgeS005G039082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01LogY ^ 2) 5 q11EdgeS005G039082F01LogP5 q11EdgeS005G039082F01LogP6 q11EdgeS005G039082F01LogP5_exact hBridge19
def q11EdgeS005G039082F01LogPositive : QI := ⟨((330357215987 : Rat) / 549755813888), ((660714431977 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082F01LogPositive_exact : logPos q11EdgeS005G039082F01LogArgument q11EdgeS005G039082F01LogK = q11EdgeS005G039082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082F01LogArgument q11EdgeS005G039082F01LogK q11EdgeS005G039082F01LogDown q11EdgeS005G039082F01LogUp q11EdgeS005G039082F01LogY q11EdgeS005G039082F01LogH0 q11EdgeS005G039082F01LogP6 q11EdgeS005G039082F01LogPositive
    q11EdgeS005G039082F01LogDown_exact q11EdgeS005G039082F01LogUp_exact q11EdgeS005G039082F01LogY_exact q11EdgeS005G039082F01LogH0_exact q11EdgeS005G039082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F01LogDown = N3.frac (501319338185) (549755813888) := by simp only [q11EdgeS005G039082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082F01LogUp = N3.frac (1002638676371) (1099511627776) := by simp only [q11EdgeS005G039082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082F01LogY = N3.frac (-48436475703) (1051075152073) := by simp only [q11EdgeS005G039082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082F01LogH0 = N3.frac (8234086146822477451737849756269502064702879360003133844325233941780687329645216388391429323110064782834881403293750129404) (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245) := by simp only [q11EdgeS005G039082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082F01LogP6 = N3.frac (166751761334489416812063761674212055996701892330642669725091062190618257187239783731119320996523236314349719587646190865115126241) (1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521) := by simp only [q11EdgeS005G039082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (501319338185 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1051075152073 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-48436475703 : Int) * 1 < (0 : Int) * 1051075152073 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G039082F01LogY) = N3.frac (48436475703) (1051075152073) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-48436475703) (1051075152073))
  have hInt18 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-48436475703 : Int) * (8234086146822477451737849756269502064702879360003133844325233941780687329645216388391429323110064782834881403293750129404 : Int) * (8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885 : Int) = (-398830113586975819745365714845012208676889350034931982454516178250851178397000475206498877662262389248537704551524272314629951871012 : Int) * 1051075152073 * 8228254142600191158369627070398799064081255968126669388934258482856546877323087504074032746611366660029149316078806588245 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogH0) = N3.frac (-398830113586975819745365714845012208676889350034931982454516178250851178397000475206498877662262389248537704551524272314629951871012) (8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-398830113586975819745365714845012208676889350034931982454516178250851178397000475206498877662262389248537704551524272314629951871012 : Int) * (8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885 : Int) = (-797660227173951639490731429690024417353778700069863964909032356501702356794000950412997755324524778497075409103048544629259903742024 : Int) * 1 * 8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogH0)) = N3.frac (-797660227173951639490731429690024417353778700069863964909032356501702356794000950412997755324524778497075409103048544629259903742024) (8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1910904576740580752770807203953025246975217428930955364718684430603336752081740355930041844683573059177840823374878471311445757173125939082540779763050437033 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48436475703 : Int) * (166751761334489416812063761674212055996701892330642669725091062190618257187239783731119320996523236314349719587646190865115126241 : Int) * (1910904576740580752770807203953025246975217428930955364718684430603336752081740355930041844683573059177840823374878471311445757173125939082540779763050437033 : Int) = (8076867636310451493328166109619754851953926656007295714514426923258343168797944906327335676441955483214927463051887902798649362469974222423 : Int) * 1051075152073 * 1818047523026082614109693245914558200899658105765286251384828222304169066546000902961298221963293343057281606569362524547514270303249826374359521 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) = N3.frac (8076867636310451493328166109619754851953926656007295714514426923258343168797944906327335676441955483214927463051887902798649362469974222423) (1910904576740580752770807203953025246975217428930955364718684430603336752081740355930041844683573059177840823374878471311445757173125939082540779763050437033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1051075152073 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-48436475703 : Int) * (-48436475703 : Int) * (1104758975305280076197329 : Int) = (2346092178527309344209 : Int) * 1051075152073 * 1051075152073 := by decide +kernel
  have hBridge37 : (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) = N3.frac (2346092178527309344209) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G039082F01LogY ^ 2) = (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogY) := pow_two q11EdgeS005G039082F01LogY
  have hBridge39 : (q11EdgeS005G039082F01LogY ^ 2) = N3.frac (2346092178527309344209) (1104758975305280076197329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1104758975305280076197329 - (2346092178527309344209 : Int) * 1) * (1104758975305280076197329 : Int) = (1102412883126752766853120 : Int) * 1 * 1104758975305280076197329 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2)) = N3.frac (1102412883126752766853120) (1104758975305280076197329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1910904576740580752770807203953025246975217428930955364718684430603336752081740355930041844683573059177840823374878471311445757173125939082540779763050437033 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1104758975305280076197329 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1906846534777025511485155831619170032760260540614675632590852841478123897781795947683646983272028045844908265434426836954175159827759897250967067755271946240 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1102412883126752766853120 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (8076867636310451493328166109619754851953926656007295714514426923258343168797944906327335676441955483214927463051887902798649362469974222423 : Int) * 1104758975305280076197329 * (1906846534777025511485155831619170032760260540614675632590852841478123897781795947683646983272028045844908265434426836954175159827759897250967067755271946240 : Int) = (8076867636310451493328166109619754851953926656007295714514426923258343168797944906327335676441955483214927463051887902798649362469974222423 : Int) * 1910904576740580752770807203953025246975217428930955364718684430603336752081740355930041844683573059177840823374878471311445757173125939082540779763050437033 * (1102412883126752766853120 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) / ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2))) = N3.frac (8076867636310451493328166109619754851953926656007295714514426923258343168797944906327335676441955483214927463051887902798649362469974222423) (1906846534777025511485155831619170032760260540614675632590852841478123897781795947683646983272028045844908265434426836954175159827759897250967067755271946240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1906846534777025511485155831619170032760260540614675632590852841478123897781795947683646983272028045844908265434426836954175159827759897250967067755271946240 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (8076867636310451493328166109619754851953926656007295714514426923258343168797944906327335676441955483214927463051887902798649362469974222423 : Int) * (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 : Int) = (8076867636310451493328166109619754851953926656007295714514426923258343168797944906327335676441955483214927463051887902798649362469974222423 : Int) * 1 * 1906846534777025511485155831619170032760260540614675632590852841478123897781795947683646983272028045844908265434426836954175159827759897250967067755271946240 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) / ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2)))) = N3.frac (8076867636310451493328166109619754851953926656007295714514426923258343168797944906327335676441955483214927463051887902798649362469974222423) (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G039082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G039082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G039082F01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G039082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1002638676371 : Int) * 549755813888 - (501319338185 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G039082F01LogUp - q11EdgeS005G039082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1002638676370 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (501319338185 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1002638676370 : Int) = (1 : Int) * 1099511627776 * (501319338185 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082F01LogUp - q11EdgeS005G039082F01LogDown) / q11EdgeS005G039082F01LogDown) = N3.frac (1) (1002638676370) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-797660227173951639490731429690024417353778700069863964909032356501702356794000950412997755324524778497075409103048544629259903742024 : Int) * 953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 - (8076867636310451493328166109619754851953926656007295714514426923258343168797944906327335676441955483214927463051887902798649362469974222423 : Int) * 8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885) * (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 : Int) = (-87935091079437669096521687675013321031571341868984303623103908834383177001872099884405541139886142359676546156975123236878916223745210580799512621852173911 : Int) * 8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885 * 953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) / ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2))))) = N3.frac (-87935091079437669096521687675013321031571341868984303623103908834383177001872099884405541139886142359676546156975123236878916223745210580799512621852173911) (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G039082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-87935091079437669096521687675013321031571341868984303623103908834383177001872099884405541139886142359676546156975123236878916223745210580799512621852173911 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120) * (90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000 : Int) = (54638629778972701874132433048668583365611917598583573775047214777896764808640368189030941398926619654570110151402626531601398942733996250856828409953509059146430815235929 : Int) * 953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) / ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2))))) + ((q11EdgeS005G039082F01LogK : Rat) * L2.lo)) = N3.frac (54638629778972701874132433048668583365611917598583573775047214777896764808640368189030941398926619654570110151402626531601398942733996250856828409953509059146430815235929) (90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (190684653477702551148515583161917003276026054061467563259085284147812389778179594768364698327202804584490826543442683695417515982775989725096706775527194624 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-797660227173951639490731429690024417353778700069863964909032356501702356794000950412997755324524778497075409103048544629259903742024 : Int) * 953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 + (8076867636310451493328166109619754851953926656007295714514426923258343168797944906327335676441955483214927463051887902798649362469974222423 : Int) * 8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885) * (190684653477702551148515583161917003276026054061467563259085284147812389778179594768364698327202804584490826543442683695417515982775989725096706775527194624 : Int) = (-17587018215887530588557283010822066875047824525894919943050119363958349594603650673543840708799265941001038654612831361404798023993880996700157536380745813 : Int) * 8648513474228788149422225799763715203035776188727577868901069718267935272526017473498499976194924087620500208010355578791967669181885 * 953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) / ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2))))) = N3.frac (-17587018215887530588557283010822066875047824525894919943050119363958349594603650673543840708799265941001038654612831361404798023993880996700157536380745813) (190684653477702551148515583161917003276026054061467563259085284147812389778179594768364698327202804584490826543442683695417515982775989725096706775527194624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (190684653477702551148515583161917003276026054061467563259085284147812389778179594768364698327202804584490826543442683695417515982775989725096706775527194624 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1002638676370 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-17587018215887530588557283010822066875047824525894919943050119363958349594603650673543840708799265941001038654612831361404798023993880996700157536380745813 : Int) * 1002638676370 + (1 : Int) * 190684653477702551148515583161917003276026054061467563259085284147812389778179594768364698327202804584490826543442683695417515982775989725096706775527194624) * (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 : Int) = (-87935091078486738829997218665669225354938000035567485253847448767306027143594209444239034779636634239973155449639320023598308854299193083939173777247525289 : Int) * 190684653477702551148515583161917003276026054061467563259085284147812389778179594768364698327202804584490826543442683695417515982775989725096706775527194624 * 1002638676370 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) / ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2))))) + ((q11EdgeS005G039082F01LogUp - q11EdgeS005G039082F01LogDown) / q11EdgeS005G039082F01LogDown)) = N3.frac (-87935091078486738829997218665669225354938000035567485253847448767306027143594209444239034779636634239973155449639320023598308854299193083939173777247525289) (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G039082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-87935091078486738829997218665669225354938000035567485253847448767306027143594209444239034779636634239973155449639320023598308854299193083939173777247525289 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120) * (90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000 : Int) = (54638629779063389651411132186998338045518373568320283692653243366895987342302526855728020896181983700051335565580694429035925529472890800735657071349395344034267608551591 : Int) * 953423267388512755742577915809585016380130270307337816295426420739061948890897973841823491636014022922454132717213418477087579913879948625483533877635973120 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) / ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2))))) + ((q11EdgeS005G039082F01LogUp - q11EdgeS005G039082F01LogDown) / q11EdgeS005G039082F01LogDown)) + ((q11EdgeS005G039082F01LogK : Rat) * L2.hi)) = N3.frac (54638629779063389651411132186998338045518373568320283692653243366895987342302526855728020896181983700051335565580694429035925529472890800735657071349395344034267608551591) (90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (660714431974 : Int) * 90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000 ≤ (54638629778972701874132433048668583365611917598583573775047214777896764808640368189030941398926619654570110151402626531601398942733996250856828409953509059146430815235929 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (54638629778972701874132433048668583365611917598583573775047214777896764808640368189030941398926619654570110151402626531601398942733996250856828409953509059146430815235929 : Int) * 1099511627776 < ((660714431974 : Int)+1) * 90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) / ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2))))) + ((q11EdgeS005G039082F01LogK : Rat) * L2.lo))) = N3.frac (660714431974) 1099511627776 := root129_rdn_cert (660714431974 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((660714431977 : Int)-1) * 90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000 < (54638629779063389651411132186998338045518373568320283692653243366895987342302526855728020896181983700051335565580694429035925529472890800735657071349395344034267608551591 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (54638629779063389651411132186998338045518373568320283692653243366895987342302526855728020896181983700051335565580694429035925529472890800735657071349395344034267608551591 : Int) * 1099511627776 ≤ (660714431977 : Int) * 90925528277255321096666137295683385503781344443067342404883043359667010201539800056631421245194818775411046287270871970852621070278162825153687846912000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) / ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2))))) + ((q11EdgeS005G039082F01LogUp - q11EdgeS005G039082F01LogDown) / q11EdgeS005G039082F01LogDown)) + ((q11EdgeS005G039082F01LogK : Rat) * L2.hi))) = N3.frac (660714431977) 1099511627776 := root129_rup_cert (660714431977 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G039082F01LogPositive.lo = N3.frac (330357215987) (549755813888) := by simp only [q11EdgeS005G039082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G039082F01LogPositive.hi = N3.frac (660714431977) (1099511627776) := by simp only [q11EdgeS005G039082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (660714431974 : Int) * 549755813888 = (330357215987 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) / ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2))))) + ((q11EdgeS005G039082F01LogK : Rat) * L2.lo))) = q11EdgeS005G039082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (660714431977 : Int) * 1099511627776 = (660714431977 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G039082F01LogY * q11EdgeS005G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F01LogY) * q11EdgeS005G039082F01LogP6) / ((1 : Rat) - (q11EdgeS005G039082F01LogY ^ 2))))) + ((q11EdgeS005G039082F01LogUp - q11EdgeS005G039082F01LogDown) / q11EdgeS005G039082F01LogDown)) + ((q11EdgeS005G039082F01LogK : Rat) * L2.hi))) = q11EdgeS005G039082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G039082F01LogValue : QI := ⟨((330357215987 : Rat) / 549755813888), ((660714431977 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082F01LogValue_exact : logI q11EdgeS005G039082F01LogArgument = q11EdgeS005G039082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082F01LogArgument q11EdgeS005G039082F01LogK q11EdgeS005G039082F01LogPositive q11EdgeS005G039082F01LogValue q11EdgeS005G039082F01LogK_exact q11EdgeS005G039082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F01LogArgument = N3.frac (2010567251722206493484790428069048725219681634065801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (2010567251722206493484790428069048725219681634065801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082F01LogPositive.lo = N3.frac (330357215987) (549755813888) := by simp only [q11EdgeS005G039082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082F01LogPositive.hi = N3.frac (660714431977) (1099511627776) := by simp only [q11EdgeS005G039082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082F01LogValue.lo = N3.frac (330357215987) (549755813888) := by simp only [q11EdgeS005G039082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082F01LogValue.hi = N3.frac (660714431977) (1099511627776) := by simp only [q11EdgeS005G039082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (330357215987 : Int) * 549755813888 = (330357215987 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082F01LogPositive.lo = q11EdgeS005G039082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (660714431977 : Int) * 1099511627776 = (660714431977 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082F01LogPositive.hi = q11EdgeS005G039082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082F01AtanMagnitude : Rat := ((44829641915329082807827901 : Rat) / 932983100370150000000000)
def q11EdgeS005G039082F01AtanReduced : Rat := ((932983100370150000000000 : Rat) / 44829641915329082807827901)
def q11EdgeS005G039082F01AtanRatio : Rat := ((932983100370150000000000 : Rat) / 44829641915329082807827901)
def q11EdgeS005G039082F01AtanDown : Rat := ((22882756219 : Rat) / 1099511627776)
def q11EdgeS005G039082F01AtanUp : Rat := ((5720689055 : Rat) / 274877906944)
def q11EdgeS005G039082F01AtanIndex : Nat := 0
theorem q11EdgeS005G039082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082F01AtanArgument = q11EdgeS005G039082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082F01AtanArgument = N3.frac (44829641915329082807827901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 932983100370150000000000 ≤ (44829641915329082807827901 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G039082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G039082F01AtanMagnitude = N3.frac (44829641915329082807827901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44829641915329082807827901 : Int) * 932983100370150000000000 = (44829641915329082807827901 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G039082F01AtanArgument = q11EdgeS005G039082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G039082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082F01AtanMagnitude = q11EdgeS005G039082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G039082F01AtanMagnitude = N3.frac (44829641915329082807827901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 932983100370150000000000 < (44829641915329082807827901 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (44829641915329082807827901 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44829641915329082807827901 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 932983100370150000000000 * (44829641915329082807827901 : Int) = (932983100370150000000000 : Int) * 1 * (44829641915329082807827901 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082F01AtanMagnitude) = N3.frac (932983100370150000000000) (44829641915329082807827901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082F01AtanReduced = N3.frac (932983100370150000000000) (44829641915329082807827901) := by simp only [q11EdgeS005G039082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (44829641915329082807827901 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (44829641915329082807827901 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (932983100370150000000000 : Int) * 44829641915329082807827901 = (932983100370150000000000 : Int) * 44829641915329082807827901 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082F01AtanMagnitude) = q11EdgeS005G039082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082F01AtanIndex_exact : atIdx q11EdgeS005G039082F01AtanReduced = q11EdgeS005G039082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G039082F01AtanReduced = N3.frac (932983100370150000000000) (44829641915329082807827901) := by simp only [q11EdgeS005G039082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (44829641915329082807827901 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (932983100370150000000000 : Int) * 8 < (1 : Int) * 44829641915329082807827901 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082F01AtanIndex]
theorem q11EdgeS005G039082F01AtanRatio_exact : (q11EdgeS005G039082F01AtanReduced - (q11EdgeS005G039082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082F01AtanReduced * ((q11EdgeS005G039082F01AtanIndex : Rat) / 4)) = q11EdgeS005G039082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G039082F01AtanReduced = N3.frac (932983100370150000000000) (44829641915329082807827901) := by simp only [q11EdgeS005G039082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (44829641915329082807827901 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44829641915329082807827901 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((932983100370150000000000 : Int) * 1 - (0 : Int) * 44829641915329082807827901) * (44829641915329082807827901 : Int) = (932983100370150000000000 : Int) * 44829641915329082807827901 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082F01AtanReduced - ((q11EdgeS005G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (932983100370150000000000) (44829641915329082807827901) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (44829641915329082807827901 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (932983100370150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 44829641915329082807827901 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F01AtanReduced * ((q11EdgeS005G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082F01AtanReduced * ((q11EdgeS005G039082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (44829641915329082807827901 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44829641915329082807827901 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (932983100370150000000000 : Int) * 1 * (44829641915329082807827901 : Int) = (932983100370150000000000 : Int) * 44829641915329082807827901 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082F01AtanReduced - ((q11EdgeS005G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082F01AtanReduced * ((q11EdgeS005G039082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (932983100370150000000000) (44829641915329082807827901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082F01AtanRatio = N3.frac (932983100370150000000000) (44829641915329082807827901) := by simp only [q11EdgeS005G039082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (44829641915329082807827901 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (44829641915329082807827901 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (932983100370150000000000 : Int) * 44829641915329082807827901 = (932983100370150000000000 : Int) * 44829641915329082807827901 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082F01AtanReduced - ((q11EdgeS005G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082F01AtanReduced * ((q11EdgeS005G039082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082F01AtanDown_exact : rdn q11EdgeS005G039082F01AtanRatio = q11EdgeS005G039082F01AtanDown := by
  have hBridge1 : q11EdgeS005G039082F01AtanRatio = N3.frac (932983100370150000000000) (44829641915329082807827901) := by simp only [q11EdgeS005G039082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (44829641915329082807827901 : Nat) := by decide +kernel
  have hInt3 : (22882756219 : Int) * 44829641915329082807827901 ≤ (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 < ((22882756219 : Int)+1) * 44829641915329082807827901 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082F01AtanRatio) = N3.frac (22882756219) 1099511627776 := root129_rdn_cert (22882756219 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22882756219 : Int) * 1099511627776 = (22882756219 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082F01AtanRatio) = q11EdgeS005G039082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082F01AtanUp_exact : rup q11EdgeS005G039082F01AtanRatio = q11EdgeS005G039082F01AtanUp := by
  have hBridge1 : q11EdgeS005G039082F01AtanRatio = N3.frac (932983100370150000000000) (44829641915329082807827901) := by simp only [q11EdgeS005G039082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (44829641915329082807827901 : Nat) := by decide +kernel
  have hInt3 : ((22882756220 : Int)-1) * 44829641915329082807827901 < (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 ≤ (22882756220 : Int) * 44829641915329082807827901 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082F01AtanRatio) = N3.frac (22882756220) 1099511627776 := root129_rup_cert (22882756220 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082F01AtanUp = N3.frac (5720689055) (274877906944) := by simp only [q11EdgeS005G039082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22882756220 : Int) * 274877906944 = (5720689055 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082F01AtanRatio) = q11EdgeS005G039082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082F01AtanH0 : Rat := ((8946204357276190934788383447606746618245922739249943362576729648254365640643128204204328252433555428904807532358528312762013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G039082F01AtanH1 : Rat := ((2466424090695994884382321173470858705856971402001149765616346042685809636442567060958758044707078107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G039082F01AtanH2 : Rat := ((1224046333687610860662394092260088245729094421221146145761494724331836294893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G039082F01AtanH3 : Rat := ((144639936953663124174459698598225331876316212480975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G039082F01AtanH4 : Rat := ((13293471430971317273184287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G039082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082F01AtanP1 : Rat := ((523620532178183175961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G039082F01AtanP2 : Rat := ((274178461718563762812046106699548688273521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G039082F01AtanP3 : Rat := ((143565472036869980848680547807883527914173892415099529640028681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G039082F01AtanP4 : Rat := ((75173828870357934752685548818454552845186567364229882521213549183655857455709737441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G039082F01AtanP5 : Rat := ((39362560278968492402891585246121470541039247276207340180589493043685797935323578710735800522590812855801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G039082F01AtanP6 : Rat := ((20611044761169296407702962334296798380437191969841312476888688885262819911449485870165805703972150110165953468819210502599761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G039082F01AtanH6_exact : hsum (-q11EdgeS005G039082F01AtanDown ^ 2) 6 0 = q11EdgeS005G039082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge8 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (-523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082F01AtanH5_exact : hsum (-q11EdgeS005G039082F01AtanDown ^ 2) 5 1 = q11EdgeS005G039082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge8 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (-523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-523620532178183175961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH6)) = q11EdgeS005G039082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F01AtanDown ^ 2) 5 0 q11EdgeS005G039082F01AtanH6 q11EdgeS005G039082F01AtanH5 q11EdgeS005G039082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_84ced9a73ed330d4 : q11EdgeS005G039082F01AtanH4 = N3.frac (13293471430971317273184287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanH4_exact : hsum (-q11EdgeS005G039082F01AtanDown ^ 2) 4 2 = q11EdgeS005G039082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge8 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (-523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F01AtanH4 = N3.frac (13293471430971317273184287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84ced9a73ed330d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-523620532178183175961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-523620532178183175961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH5) = N3.frac (-523620532178183175961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-523620532178183175961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293471430971317273184287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH5)) = N3.frac (13293471430971317273184287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293471430971317273184287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293471430971317273184287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH5)) = q11EdgeS005G039082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F01AtanDown ^ 2) 4 1 q11EdgeS005G039082F01AtanH5 q11EdgeS005G039082F01AtanH4 q11EdgeS005G039082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87549003b153641f : q11EdgeS005G039082F01AtanH3 = N3.frac (144639936953663124174459698598225331876316212480975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanH3_exact : hsum (-q11EdgeS005G039082F01AtanDown ^ 2) 3 3 = q11EdgeS005G039082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge8 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (-523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F01AtanH3 = N3.frac (144639936953663124174459698598225331876316212480975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87549003b153641f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F01AtanH4 = N3.frac (13293471430971317273184287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84ced9a73ed330d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-523620532178183175961 : Int) * (13293471430971317273184287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6960734585180675386442834383812438517301324807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH4) = N3.frac (-6960734585180675386442834383812438517301324807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6960734585180675386442834383812438517301324807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144639936953663124174459698598225331876316212480975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH4)) = N3.frac (144639936953663124174459698598225331876316212480975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144639936953663124174459698598225331876316212480975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144639936953663124174459698598225331876316212480975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH4)) = q11EdgeS005G039082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F01AtanDown ^ 2) 3 2 q11EdgeS005G039082F01AtanH4 q11EdgeS005G039082F01AtanH3 q11EdgeS005G039082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cdfa157b240be459 : q11EdgeS005G039082F01AtanH2 = N3.frac (1224046333687610860662394092260088245729094421221146145761494724331836294893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanH2_exact : hsum (-q11EdgeS005G039082F01AtanDown ^ 2) 2 4 = q11EdgeS005G039082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge8 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (-523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F01AtanH2 = N3.frac (1224046333687610860662394092260088245729094421221146145761494724331836294893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cdfa157b240be459
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F01AtanH3 = N3.frac (144639936953663124174459698598225331876316212480975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87549003b153641f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-523620532178183175961 : Int) * (144639936953663124174459698598225331876316212480975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-75736440761895947766215150950857147870383862731558443355674632789841975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH3) = N3.frac (-75736440761895947766215150950857147870383862731558443355674632789841975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-75736440761895947766215150950857147870383862731558443355674632789841975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224046333687610860662394092260088245729094421221146145761494724331836294893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH3)) = N3.frac (1224046333687610860662394092260088245729094421221146145761494724331836294893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224046333687610860662394092260088245729094421221146145761494724331836294893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224046333687610860662394092260088245729094421221146145761494724331836294893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH3)) = q11EdgeS005G039082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F01AtanDown ^ 2) 2 3 q11EdgeS005G039082F01AtanH3 q11EdgeS005G039082F01AtanH2 q11EdgeS005G039082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5146dc69473fd5ab : q11EdgeS005G039082F01AtanH1 = N3.frac (2466424090695994884382321173470858705856971402001149765616346042685809636442567060958758044707078107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanH1_exact : hsum (-q11EdgeS005G039082F01AtanDown ^ 2) 1 5 = q11EdgeS005G039082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge8 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (-523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F01AtanH1 = N3.frac (2466424090695994884382321173470858705856971402001149765616346042685809636442567060958758044707078107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5146dc69473fd5ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F01AtanH2 = N3.frac (1224046333687610860662394092260088245729094421221146145761494724331836294893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cdfa157b240be459
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-523620532178183175961 : Int) * (1224046333687610860662394092260088245729094421221146145761494724331836294893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-640935792656260783928897154973986509152321320784183672487014348854146834072774317763165704667173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH2) = N3.frac (-640935792656260783928897154973986509152321320784183672487014348854146834072774317763165704667173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-640935792656260783928897154973986509152321320784183672487014348854146834072774317763165704667173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466424090695994884382321173470858705856971402001149765616346042685809636442567060958758044707078107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH2)) = N3.frac (2466424090695994884382321173470858705856971402001149765616346042685809636442567060958758044707078107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466424090695994884382321173470858705856971402001149765616346042685809636442567060958758044707078107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466424090695994884382321173470858705856971402001149765616346042685809636442567060958758044707078107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH2)) = q11EdgeS005G039082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F01AtanDown ^ 2) 1 4 q11EdgeS005G039082F01AtanH2 q11EdgeS005G039082F01AtanH1 q11EdgeS005G039082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea46057042b72657 : q11EdgeS005G039082F01AtanH0 = N3.frac (8946204357276190934788383447606746618245922739249943362576729648254365640643128204204328252433555428904807532358528312762013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanH0_exact : hsum (-q11EdgeS005G039082F01AtanDown ^ 2) 0 6 = q11EdgeS005G039082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge8 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (-523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F01AtanH0 = N3.frac (8946204357276190934788383447606746618245922739249943362576729648254365640643128204204328252433555428904807532358528312762013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea46057042b72657
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F01AtanH1 = N3.frac (2466424090695994884382321173470858705856971402001149765616346042685809636442567060958758044707078107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5146dc69473fd5ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-523620532178183175961 : Int) * (2466424090695994884382321173470858705856971402001149765616346042685809636442567060958758044707078107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1291470294947328369376483383689526306507832903316109381505022158978369645226535187392896682122157020596958527041751785827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH1) = N3.frac (-1291470294947328369376483383689526306507832903316109381505022158978369645226535187392896682122157020596958527041751785827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1291470294947328369376483383689526306507832903316109381505022158978369645226535187392896682122157020596958527041751785827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946204357276190934788383447606746618245922739249943362576729648254365640643128204204328252433555428904807532358528312762013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH1)) = N3.frac (8946204357276190934788383447606746618245922739249943362576729648254365640643128204204328252433555428904807532358528312762013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946204357276190934788383447606746618245922739249943362576729648254365640643128204204328252433555428904807532358528312762013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946204357276190934788383447606746618245922739249943362576729648254365640643128204204328252433555428904807532358528312762013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082F01AtanDown ^ 2)) * q11EdgeS005G039082F01AtanH1)) = q11EdgeS005G039082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F01AtanDown ^ 2) 0 5 q11EdgeS005G039082F01AtanH1 q11EdgeS005G039082F01AtanH0 q11EdgeS005G039082F01AtanH1_exact hBridge33
theorem q11EdgeS005G039082F01AtanP0_exact : (q11EdgeS005G039082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G039082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5bd2441c9c26048b : q11EdgeS005G039082F01AtanP1 = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanP1_exact : (q11EdgeS005G039082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G039082F01AtanP1 = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5bd2441c9c26048b
  have hBridge2 : q11EdgeS005G039082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge10 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (523620532178183175961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F01AtanP0 * (q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (523620532178183175961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (523620532178183175961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F01AtanP0 * (q11EdgeS005G039082F01AtanDown ^ 2)) = q11EdgeS005G039082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01AtanDown ^ 2) 0 q11EdgeS005G039082F01AtanP0 q11EdgeS005G039082F01AtanP1 q11EdgeS005G039082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa24f21a4121a4da : q11EdgeS005G039082F01AtanP2 = N3.frac (274178461718563762812046106699548688273521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanP2_exact : (q11EdgeS005G039082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G039082F01AtanP2 = N3.frac (274178461718563762812046106699548688273521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa24f21a4121a4da
  have hBridge2 : q11EdgeS005G039082F01AtanP1 = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5bd2441c9c26048b
  have hBridge3 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge10 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (523620532178183175961 : Int) * (523620532178183175961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (274178461718563762812046106699548688273521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F01AtanP1 * (q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (274178461718563762812046106699548688273521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (274178461718563762812046106699548688273521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (274178461718563762812046106699548688273521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F01AtanP1 * (q11EdgeS005G039082F01AtanDown ^ 2)) = q11EdgeS005G039082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01AtanDown ^ 2) 1 q11EdgeS005G039082F01AtanP1 q11EdgeS005G039082F01AtanP2 q11EdgeS005G039082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f0f9c41e1d84fb54 : q11EdgeS005G039082F01AtanP3 = N3.frac (143565472036869980848680547807883527914173892415099529640028681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanP3_exact : (q11EdgeS005G039082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G039082F01AtanP3 = N3.frac (143565472036869980848680547807883527914173892415099529640028681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0f9c41e1d84fb54
  have hBridge2 : q11EdgeS005G039082F01AtanP2 = N3.frac (274178461718563762812046106699548688273521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa24f21a4121a4da
  have hBridge3 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge10 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (274178461718563762812046106699548688273521 : Int) * (523620532178183175961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (143565472036869980848680547807883527914173892415099529640028681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F01AtanP2 * (q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (143565472036869980848680547807883527914173892415099529640028681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143565472036869980848680547807883527914173892415099529640028681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (143565472036869980848680547807883527914173892415099529640028681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F01AtanP2 * (q11EdgeS005G039082F01AtanDown ^ 2)) = q11EdgeS005G039082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01AtanDown ^ 2) 2 q11EdgeS005G039082F01AtanP2 q11EdgeS005G039082F01AtanP3 q11EdgeS005G039082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f92e399d3ebbab36 : q11EdgeS005G039082F01AtanP4 = N3.frac (75173828870357934752685548818454552845186567364229882521213549183655857455709737441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanP4_exact : (q11EdgeS005G039082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G039082F01AtanP4 = N3.frac (75173828870357934752685548818454552845186567364229882521213549183655857455709737441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f92e399d3ebbab36
  have hBridge2 : q11EdgeS005G039082F01AtanP3 = N3.frac (143565472036869980848680547807883527914173892415099529640028681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0f9c41e1d84fb54
  have hBridge3 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge10 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143565472036869980848680547807883527914173892415099529640028681 : Int) * (523620532178183175961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (75173828870357934752685548818454552845186567364229882521213549183655857455709737441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F01AtanP3 * (q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (75173828870357934752685548818454552845186567364229882521213549183655857455709737441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75173828870357934752685548818454552845186567364229882521213549183655857455709737441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (75173828870357934752685548818454552845186567364229882521213549183655857455709737441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F01AtanP3 * (q11EdgeS005G039082F01AtanDown ^ 2)) = q11EdgeS005G039082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01AtanDown ^ 2) 3 q11EdgeS005G039082F01AtanP3 q11EdgeS005G039082F01AtanP4 q11EdgeS005G039082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_179a80e7ede99ef2 : q11EdgeS005G039082F01AtanP5 = N3.frac (39362560278968492402891585246121470541039247276207340180589493043685797935323578710735800522590812855801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanP5_exact : (q11EdgeS005G039082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G039082F01AtanP5 = N3.frac (39362560278968492402891585246121470541039247276207340180589493043685797935323578710735800522590812855801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_179a80e7ede99ef2
  have hBridge2 : q11EdgeS005G039082F01AtanP4 = N3.frac (75173828870357934752685548818454552845186567364229882521213549183655857455709737441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f92e399d3ebbab36
  have hBridge3 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge10 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75173828870357934752685548818454552845186567364229882521213549183655857455709737441 : Int) * (523620532178183175961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (39362560278968492402891585246121470541039247276207340180589493043685797935323578710735800522590812855801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F01AtanP4 * (q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (39362560278968492402891585246121470541039247276207340180589493043685797935323578710735800522590812855801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39362560278968492402891585246121470541039247276207340180589493043685797935323578710735800522590812855801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (39362560278968492402891585246121470541039247276207340180589493043685797935323578710735800522590812855801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F01AtanP4 * (q11EdgeS005G039082F01AtanDown ^ 2)) = q11EdgeS005G039082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01AtanDown ^ 2) 4 q11EdgeS005G039082F01AtanP4 q11EdgeS005G039082F01AtanP5 q11EdgeS005G039082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41f108c152f199e1 : q11EdgeS005G039082F01AtanP6 = N3.frac (20611044761169296407702962334296798380437191969841312476888688885262819911449485870165805703972150110165953468819210502599761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanP6_exact : (q11EdgeS005G039082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G039082F01AtanP6 = N3.frac (20611044761169296407702962334296798380437191969841312476888688885262819911449485870165805703972150110165953468819210502599761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41f108c152f199e1
  have hBridge2 : q11EdgeS005G039082F01AtanP5 = N3.frac (39362560278968492402891585246121470541039247276207340180589493043685797935323578710735800522590812855801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_179a80e7ede99ef2
  have hBridge3 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22882756219 : Int) * (22882756219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (523620532178183175961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F01AtanDown ^ 2) = (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanDown) := pow_two q11EdgeS005G039082F01AtanDown
  have hBridge10 : (q11EdgeS005G039082F01AtanDown ^ 2) = N3.frac (523620532178183175961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39362560278968492402891585246121470541039247276207340180589493043685797935323578710735800522590812855801 : Int) * (523620532178183175961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20611044761169296407702962334296798380437191969841312476888688885262819911449485870165805703972150110165953468819210502599761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F01AtanP5 * (q11EdgeS005G039082F01AtanDown ^ 2)) = N3.frac (20611044761169296407702962334296798380437191969841312476888688885262819911449485870165805703972150110165953468819210502599761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20611044761169296407702962334296798380437191969841312476888688885262819911449485870165805703972150110165953468819210502599761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20611044761169296407702962334296798380437191969841312476888688885262819911449485870165805703972150110165953468819210502599761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F01AtanP5 * (q11EdgeS005G039082F01AtanDown ^ 2)) = q11EdgeS005G039082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F01AtanDown ^ 2) 5 q11EdgeS005G039082F01AtanP5 q11EdgeS005G039082F01AtanP6 q11EdgeS005G039082F01AtanP5_exact hBridge19
def q11EdgeS005G039082F01AtanSeries : QI := ⟨((3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501 : Rat) / (45045 * 2 ^ 520)), ((3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G039082F01AtanShifted : QI := ⟨((3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501 : Rat) / (45045 * 2 ^ 520)), ((3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G039082F01AtanPositive : QI := ⟨((4570909666674220925022739653988450221482406951162455705010510274048981603231607918357277776865212218568557045977515579212014436837831552770530253391957779246095608366595218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4570909666676903022729063551245815930042738926143240269544880903445906043861866054335259976564790516012027027660272500902267359251418038746813596360446591324307077878789530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G039082F01AtanValue : QI := ⟨((1704229372827 : Rat) / 1099511627776), ((1704229372829 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ec8be4e62e13703f : q11EdgeS005G039082F01AtanSeries.lo = N3.frac (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcdf6edd166c8aa7 : q11EdgeS005G039082F01AtanSeries.hi = N3.frac (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanSeries_exact : atser q11EdgeS005G039082F01AtanRatio = q11EdgeS005G039082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082F01AtanRatio q11EdgeS005G039082F01AtanDown q11EdgeS005G039082F01AtanUp q11EdgeS005G039082F01AtanH0 q11EdgeS005G039082F01AtanP6 q11EdgeS005G039082F01AtanSeries
    q11EdgeS005G039082F01AtanDown_exact q11EdgeS005G039082F01AtanUp_exact q11EdgeS005G039082F01AtanH0_exact q11EdgeS005G039082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F01AtanDown = N3.frac (22882756219) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082F01AtanUp = N3.frac (5720689055) (274877906944) := by simp only [q11EdgeS005G039082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082F01AtanH0 = N3.frac (8946204357276190934788383447606746618245922739249943362576729648254365640643128204204328252433555428904807532358528312762013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea46057042b72657
  have hBridge7 : q11EdgeS005G039082F01AtanP6 = N3.frac (20611044761169296407702962334296798380437191969841312476888688885262819911449485870165805703972150110165953468819210502599761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41f108c152f199e1
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22882756219 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22882756219 : Int) * (8946204357276190934788383447606746618245922739249943362576729648254365640643128204204328252433555428904807532358528312762013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (204713813392906656013660304784679941845024107432965156875400432223274267857326461074370894265091342375052696920075157486542530042708847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanH0) = N3.frac (204713813392906656013660304784679941845024107432965156875400432223274267857326461074370894265091342375052696920075157486542530042708847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22882756219 : Int) * (20611044761169296407702962334296798380437191969841312476888688885262819911449485870165805703972150110165953468819210502599761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (471637512688734087085219320859852820131738282486783153523646939360003969778197752099889217033714390936201506860687411715034796690663659 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanP6) = N3.frac (471637512688734087085219320859852820131738282486783153523646939360003969778197752099889217033714390936201506860687411715034796690663659) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (471637512688734087085219320859852820131738282486783153523646939360003969778197752099889217033714390936201506860687411715034796690663659 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (471637512688734087085219320859852820131738282486783153523646939360003969778197752099889217033714390936201506860687411715034796690663659 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanP6) / (13 : Rat)) = N3.frac (471637512688734087085219320859852820131738282486783153523646939360003969778197752099889217033714390936201506860687411715034796690663659) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((204713813392906656013660304784679941845024107432965156875400432223274267857326461074370894265091342375052696920075157486542530042708847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (471637512688734087085219320859852820131738282486783153523646939360003969778197752099889217033714390936201506860687411715034796690663659 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanH0) - ((q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanP6) / (13 : Rat))) = N3.frac (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((204713813392906656013660304784679941845024107432965156875400432223274267857326461074370894265091342375052696920075157486542530042708847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (471637512688734087085219320859852820131738282486783153523646939360003969778197752099889217033714390936201506860687411715034796690663659 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3217289590351927091152158878233637504459518685666234953446007728180964645908127100912034452084413241425277746988384859739778830887412048775942358214583579186371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanH0) + ((q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanP6) / (13 : Rat))) = N3.frac (3217289590351927091152158878233637504459518685666234953446007728180964645908127100912034452084413241425277746988384859739778830887412048775942358214583579186371) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((5720689055 : Int) * 1099511627776 - (22882756219 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082F01AtanUp - q11EdgeS005G039082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3217289590351927091152158878233637504459518685666234953446007728180964645908127100912034452084413241425277746988384859739778830887412048775942358214583579186371 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanH0) + ((q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G039082F01AtanUp - q11EdgeS005G039082F01AtanDown)) = N3.frac (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082F01AtanSeries.lo = N3.frac (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec8be4e62e13703f
  have hBridge52 : q11EdgeS005G039082F01AtanSeries.hi = N3.frac (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcdf6edd166c8aa7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanH0) - ((q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanP6) / (13 : Rat))) = q11EdgeS005G039082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanH0) + ((q11EdgeS005G039082F01AtanDown * q11EdgeS005G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G039082F01AtanUp - q11EdgeS005G039082F01AtanDown)) = q11EdgeS005G039082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_848a8b10ff7007ae : q11EdgeS005G039082F01AtanShifted.lo = N3.frac (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02da8e46a265d833 : q11EdgeS005G039082F01AtanShifted.hi = N3.frac (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanShifted_exact : atanS q11EdgeS005G039082F01AtanReduced = q11EdgeS005G039082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082F01AtanReduced q11EdgeS005G039082F01AtanRatio q11EdgeS005G039082F01AtanIndex q11EdgeS005G039082F01AtanSeries q11EdgeS005G039082F01AtanShifted
    q11EdgeS005G039082F01AtanIndex_exact q11EdgeS005G039082F01AtanRatio_exact q11EdgeS005G039082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F01AtanSeries.lo = N3.frac (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec8be4e62e13703f
  have hBridge5 : q11EdgeS005G039082F01AtanSeries.hi = N3.frac (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcdf6edd166c8aa7
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082F01AtanSeries.lo) = N3.frac (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082F01AtanSeries.hi) = N3.frac (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082F01AtanShifted.lo = N3.frac (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_848a8b10ff7007ae
  have hBridge17 : q11EdgeS005G039082F01AtanShifted.hi = N3.frac (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02da8e46a265d833
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082F01AtanSeries.lo) = q11EdgeS005G039082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082F01AtanSeries.hi) = q11EdgeS005G039082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e1741ceacd27ddd1 : q11EdgeS005G039082F01AtanPositive.lo = N3.frac (4570909666674220925022739653988450221482406951162455705010510274048981603231607918357277776865212218568557045977515579212014436837831552770530253391957779246095608366595218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_482566e86fb8774b : q11EdgeS005G039082F01AtanPositive.hi = N3.frac (4570909666676903022729063551245815930042738926143240269544880903445906043861866054335259976564790516012027027660272500902267359251418038746813596360446591324307077878789530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F01AtanPositive_exact : atanP q11EdgeS005G039082F01AtanMagnitude = q11EdgeS005G039082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082F01AtanMagnitude q11EdgeS005G039082F01AtanReduced q11EdgeS005G039082F01AtanShifted q11EdgeS005G039082F01AtanPositive
    q11EdgeS005G039082F01AtanReduced_exact q11EdgeS005G039082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F01AtanMagnitude = N3.frac (44829641915329082807827901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 932983100370150000000000 < (44829641915329082807827901 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082F01AtanShifted.lo = N3.frac (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_848a8b10ff7007ae
  have hBridge24 : q11EdgeS005G039082F01AtanShifted.hi = N3.frac (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02da8e46a265d833
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3217289590492546254601142748296221551675551861908680556782351353671415371154451970887170794442732429837772742829279263852142592215737502840415899026205420164291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4570909666674220925022739653988450221482406951162455705010510274048981603231607918357277776865212218568557045977515579212014436837831552770530253391957779246095608366595218057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082F01AtanShifted.hi) = N3.frac (4570909666674220925022739653988450221482406951162455705010510274048981603231607918357277776865212218568557045977515579212014436837831552770530253391957779246095608366595218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3217289590351927091148890430270704577236018115772676173402494781883331238654208227622269624573850331003225514714341219010590954444867485012757167073517280029501 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4570909666676903022729063551245815930042738926143240269544880903445906043861866054335259976564790516012027027660272500902267359251418038746813596360446591324307077878789530999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082F01AtanShifted.lo) = N3.frac (4570909666676903022729063551245815930042738926143240269544880903445906043861866054335259976564790516012027027660272500902267359251418038746813596360446591324307077878789530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082F01AtanPositive.lo = N3.frac (4570909666674220925022739653988450221482406951162455705010510274048981603231607918357277776865212218568557045977515579212014436837831552770530253391957779246095608366595218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1741ceacd27ddd1
  have hBridge46 : q11EdgeS005G039082F01AtanPositive.hi = N3.frac (4570909666676903022729063551245815930042738926143240269544880903445906043861866054335259976564790516012027027660272500902267359251418038746813596360446591324307077878789530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_482566e86fb8774b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4570909666674220925022739653988450221482406951162455705010510274048981603231607918357277776865212218568557045977515579212014436837831552770530253391957779246095608366595218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4570909666674220925022739653988450221482406951162455705010510274048981603231607918357277776865212218568557045977515579212014436837831552770530253391957779246095608366595218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082F01AtanShifted.hi) = q11EdgeS005G039082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4570909666676903022729063551245815930042738926143240269544880903445906043861866054335259976564790516012027027660272500902267359251418038746813596360446591324307077878789530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4570909666676903022729063551245815930042738926143240269544880903445906043861866054335259976564790516012027027660272500902267359251418038746813596360446591324307077878789530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082F01AtanShifted.lo) = q11EdgeS005G039082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082F01AtanValue_exact : atanI q11EdgeS005G039082F01AtanArgument = q11EdgeS005G039082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082F01AtanArgument q11EdgeS005G039082F01AtanMagnitude q11EdgeS005G039082F01AtanPositive q11EdgeS005G039082F01AtanValue
    q11EdgeS005G039082F01AtanMagnitude_exact q11EdgeS005G039082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F01AtanArgument = N3.frac (44829641915329082807827901) (932983100370150000000000) := by simp only [q11EdgeS005G039082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 932983100370150000000000 ≤ (44829641915329082807827901 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G039082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082F01AtanPositive.lo = N3.frac (4570909666674220925022739653988450221482406951162455705010510274048981603231607918357277776865212218568557045977515579212014436837831552770530253391957779246095608366595218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1741ceacd27ddd1
  have hBridge10 : q11EdgeS005G039082F01AtanPositive.hi = N3.frac (4570909666676903022729063551245815930042738926143240269544880903445906043861866054335259976564790516012027027660272500902267359251418038746813596360446591324307077878789530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_482566e86fb8774b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704229372827 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4570909666674220925022739653988450221482406951162455705010510274048981603231607918357277776865212218568557045977515579212014436837831552770530253391957779246095608366595218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 214139071581981142136046654722995452287743414078407536126846515866887181292914000104696477043284571552716042242516491080825507818723271833992540881838290880112748749737951232 rfl
  have hInt13 : (4570909666674220925022739653988450221482406951162455705010510274048981603231607918357277776865212218568557045977515579212014436837831552770530253391957779246095608366595218057 : Int) * 1099511627776 < ((1704229372827 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2734858527071653068558835943148988623944229405201789532718650677650919755888057306389641549133122483624517771488002376891378318603464878767751129623430547519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS005G039082F01AtanPositive.lo) = N3.frac (1704229372827) 1099511627776 := root129_rdn_cert (1704229372827 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704229372829 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4570909666676903022729063551245815930042738926143240269544880903445906043861866054335259976564790516012027027660272500902267359251418038746813596360446591324307077878789530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 214139087862811213975516281745238690119113467559380695179378247802474692330700781246790453699256418176448827492949619212133575335630079110266513335431718585878453218101428223 rfl
  have hInt17 : (4570909666676903022729063551245815930042738926143240269544880903445906043861866054335259976564790516012027027660272500902267359251418038746813596360446591324307077878789530999 : Int) * 1099511627776 ≤ (1704229372829 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2734858510790822996719366316126745386112859351720816373666118945715332244850270525247547572477150637000784986237569248760070251086558071491477157169837119814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS005G039082F01AtanPositive.hi) = N3.frac (1704229372829) 1099511627776 := root129_rup_cert (1704229372829 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G039082F01AtanValue.lo = N3.frac (1704229372827) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G039082F01AtanValue.hi = N3.frac (1704229372829) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1704229372827 : Int) * 1099511627776 = (1704229372827 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G039082F01AtanPositive.lo) = q11EdgeS005G039082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1704229372829 : Int) * 1099511627776 = (1704229372829 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G039082F01AtanPositive.hi) = q11EdgeS005G039082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G039082F01 : EV := ⟨⟨((-990612404073 : Rat) / 1099511627776), ((-495306202035 : Rat) / 549755813888)⟩, ⟨((330357215987 : Rat) / 1099511627776), ((660714431977 : Rat) / 2199023255552)⟩, ⟨((1704229372827 : Rat) / 1099511627776), ((1704229372829 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G039082F01AtU_exact : edge q11EdgeS005G039082F01U q11EdgeS005G039082Y = q11EdgeS005G039082F01 := by
  refine q11Edge082_exact q11EdgeS005G039082F01U q11EdgeS005G039082Y q11EdgeS005G039082F01LogArgument q11EdgeS005G039082F01AtanArgument q11EdgeS005G039082F01LogValue q11EdgeS005G039082F01AtanValue q11EdgeS005G039082F01
    q11EdgeS005G039082F01LogArgument_exact q11EdgeS005G039082F01AtanArgument_exact q11EdgeS005G039082F01LogValue_exact q11EdgeS005G039082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F01U = N3.frac (44829641915329082807827901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 33202592173158307014245000 ≤ (44829641915329082807827901 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G039082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082F01LogValue.lo = N3.frac (330357215987) (549755813888) := by simp only [q11EdgeS005G039082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082F01LogValue.hi = N3.frac (660714431977) (1099511627776) := by simp only [q11EdgeS005G039082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (330357215987 : Int) * (1099511627776 : Int) = (330357215987 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.lo) = N3.frac (330357215987) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (660714431977 : Int) * (2199023255552 : Int) = (660714431977 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.hi) = N3.frac (660714431977) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082F01AtanValue.lo = N3.frac (1704229372827) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082F01AtanValue.hi = N3.frac (1704229372829) (1099511627776) := by simp only [q11EdgeS005G039082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((330357215987 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-769154411789 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.lo) - (1 : Rat)) = N3.frac (-769154411789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (44829641915329082807827901 : Int) * (-769154411789 : Int) * (36506636166691967400168878369669120000 : Int) = (-34480916858096440029419741718397524889 : Int) * 33202592173158307014245000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.lo) - (1 : Rat))) = N3.frac (-34480916858096440029419741718397524889) (36506636166691967400168878369669120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (1704229372827 : Int) * (57041619010456199062763872452608 : Int) = (2484401881253141759456115703125 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082F01AtanValue.lo) = N3.frac (2484401881253141759456115703125) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2808202782053228261551452182282240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-34480916858096440029419741718397524889 : Int) * 57041619010456199062763872452608 + (2484401881253141759456115703125 : Int) * 36506636166691967400168878369669120000) * (2808202782053228261551452182282240000 : Int) = (-2530069204161109946412909820645963453 : Int) * 36506636166691967400168878369669120000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F01AtanValue.lo)) = N3.frac (-2530069204161109946412909820645963453) (2808202782053228261551452182282240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((660714431977 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1538308823575 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.hi) - (1 : Rat)) = N3.frac (-1538308823575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2920530893335357392013510269573529600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (44829641915329082807827901 : Int) * (-1538308823575 : Int) * (2920530893335357392013510269573529600 : Int) = (-2758473348642335645323739847534862643 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.hi) - (1 : Rat))) = N3.frac (-2758473348642335645323739847534862643) (2920530893335357392013510269573529600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (1704229372829 : Int) * (57041619010456199062763872452608 : Int) = (2484401881256057331644772421875 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082F01AtanValue.hi) = N3.frac (2484401881256057331644772421875) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2920530893335357392013510269573529600 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2920530893335357392013510269573529600 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-2758473348642335645323739847534862643 : Int) * 57041619010456199062763872452608 + (2484401881256057331644772421875 : Int) * 2920530893335357392013510269573529600) * (2920530893335357392013510269573529600 : Int) = (-2631271972322025509943527499534862643 : Int) * 2920530893335357392013510269573529600 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F01AtanValue.hi)) = N3.frac (-2631271972322025509943527499534862643) (2920530893335357392013510269573529600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2808202782053228261551452182282240000 : Nat) := by decide +kernel
  have hInt79 : (-990612404073 : Int) * 2808202782053228261551452182282240000 ≤ (-2530069204161109946412909820645963453 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2530069204161109946412909820645963453 : Int) * 1099511627776 < ((-990612404073 : Int)+1) * 2808202782053228261551452182282240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F01AtanValue.lo))) = N3.frac (-990612404073) 1099511627776 := root129_rdn_cert (-990612404073 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2920530893335357392013510269573529600 : Nat) := by decide +kernel
  have hInt83 : ((-990612404070 : Int)-1) * 2920530893335357392013510269573529600 < (-2631271972322025509943527499534862643 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2631271972322025509943527499534862643 : Int) * 1099511627776 ≤ (-990612404070 : Int) * 2920530893335357392013510269573529600 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F01AtanValue.hi))) = N3.frac (-990612404070) 1099511627776 := root129_rup_cert (-990612404070 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082F01.g.lo = N3.frac (-990612404073) (1099511627776) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-990612404073 : Int) * 1099511627776 = (-990612404073 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F01AtanValue.lo))) = q11EdgeS005G039082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082F01.g.hi = N3.frac (-495306202035) (549755813888) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-990612404070 : Int) * 549755813888 = (-495306202035 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F01AtanValue.hi))) = q11EdgeS005G039082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082F01.l.lo = N3.frac (330357215987) (1099511627776) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (330357215987 : Int) * 1099511627776 = (330357215987 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.lo) = q11EdgeS005G039082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082F01.l.hi = N3.frac (660714431977) (2199023255552) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (660714431977 : Int) * 2199023255552 = (660714431977 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F01LogValue.hi) = q11EdgeS005G039082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082F01.a.lo = N3.frac (1704229372827) (1099511627776) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1704229372827 : Int) * 1099511627776 = (1704229372827 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082F01AtanValue.lo = q11EdgeS005G039082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082F01.a.hi = N3.frac (1704229372829) (1099511627776) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1704229372829 : Int) * 1099511627776 = (1704229372829 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082F01AtanValue.hi = q11EdgeS005G039082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082F01_exact : edge (q11EdgeS005G039082X + frequencyEdge 1) q11EdgeS005G039082Y = q11EdgeS005G039082F01 := by
  rw [q11EdgeS005G039082F01U_exact]
  exact q11EdgeS005G039082F01AtU_exact

end Li2Lean.P0.Q11Data
end
