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

def q11EdgeS005G039082P08U : Rat := ((-46477486560856261481345849 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082P08LogArgument : Rat := ((2161027214480150693971994969965515467715004349530801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082P08AtanArgument : Rat := ((-46477486560856261481345849 : Rat) / 932983100370150000000000)
theorem q11EdgeS005G039082P08U_exact : q11EdgeS005G039082X - pinnedEdge 8 = q11EdgeS005G039082P08U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 32 - (40 : Int) * 33202592173158307014245000) * (33202592173158307014245000 : Int) = (-46477486560856261481345849 : Int) * 33202592173158307014245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X - pinnedEdge 8) = N3.frac (-46477486560856261481345849) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082P08U = N3.frac (-46477486560856261481345849) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-46477486560856261481345849 : Int) * 33202592173158307014245000 = (-46477486560856261481345849 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X - pinnedEdge 8) = q11EdgeS005G039082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082P08LogArgument_exact : q11EdgeS005G039082P08U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082P08LogArgument := by
  have hBridge1 : q11EdgeS005G039082P08U = N3.frac (-46477486560856261481345849) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-46477486560856261481345849 : Int) * (-46477486560856261481345849 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (2160156757014574396582927958943015467715004349530801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P08U * q11EdgeS005G039082P08U) = N3.frac (2160156757014574396582927958943015467715004349530801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08U ^ 2) = (q11EdgeS005G039082P08U * q11EdgeS005G039082P08U) := pow_two q11EdgeS005G039082P08U
  have hBridge8 : (q11EdgeS005G039082P08U ^ 2) = N3.frac (2160156757014574396582927958943015467715004349530801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2160156757014574396582927958943015467715004349530801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (2161027214480150693971994969965515467715004349530801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082P08U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (2161027214480150693971994969965515467715004349530801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082P08LogArgument = N3.frac (2161027214480150693971994969965515467715004349530801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2161027214480150693971994969965515467715004349530801 : Int) * 1102412127017073268393229134119529166632920025000000 = (2161027214480150693971994969965515467715004349530801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082P08U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082P08AtanArgument_exact : q11EdgeS005G039082P08U / q11EdgeS005G039082Y = q11EdgeS005G039082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G039082P08U = N3.frac (-46477486560856261481345849) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-46477486560856261481345849 : Int) * 6640518434631661402849 * (932983100370150000000000 : Int) = (-46477486560856261481345849 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P08U / q11EdgeS005G039082Y) = N3.frac (-46477486560856261481345849) (932983100370150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082P08AtanArgument = N3.frac (-46477486560856261481345849) (932983100370150000000000) := by simp only [q11EdgeS005G039082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-46477486560856261481345849 : Int) * 932983100370150000000000 = (-46477486560856261481345849 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P08U / q11EdgeS005G039082Y) = q11EdgeS005G039082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082P08LogK : Int := 1
def q11EdgeS005G039082P08LogDown : Rat := ((134708840507 : Rat) / 137438953472)
def q11EdgeS005G039082P08LogUp : Rat := ((1077670724057 : Rat) / 1099511627776)
def q11EdgeS005G039082P08LogY : Rat := ((-2730112965 : Rat) / 272147793979)
theorem q11EdgeS005G039082P08LogK_exact : logRed q11EdgeS005G039082P08LogArgument = q11EdgeS005G039082P08LogK := by
  have hBridge1 : q11EdgeS005G039082P08LogArgument = N3.frac (2161027214480150693971994969965515467715004349530801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (119797580772425114470704652840994282043328087109201 : Int) * 2161027214480150693971994969965515467715004349530801 + (-234835798639654560035324126096187566447931291977632 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082P08LogArgument.num = (2161027214480150693971994969965515467715004349530801 : Int) ∧ q11EdgeS005G039082P08LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (119797580772425114470704652840994282043328087109201) (-234835798639654560035324126096187566447931291977632) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 170 ≤ 2161027214480150693971994969965515467715004349530801 := by decide +kernel
  have hInt6 : (2161027214480150693971994969965515467715004349530801 : Nat) < 2 ^ (170 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2161027214480150693971994969965515467715004349530801 = 170 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2161027214480150693971994969965515467715004349530801 : Int) * 1 * (2204824254034146536786458268239058333265840050000000 : Int) = (2161027214480150693971994969965515467715004349530801 : Int) * 1102412127017073268393229134119529166632920025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P08LogArgument / pow2z (1 : Int)) = N3.frac (2161027214480150693971994969965515467715004349530801) (2204824254034146536786458268239058333265840050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2161027214480150693971994969965515467715004349530801 : Int) * 3 ≤ (4 : Int) * 2204824254034146536786458268239058333265840050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G039082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2204824254034146536786458268239058333265840050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2204824254034146536786458268239058333265840050000000 ≤ (2161027214480150693971994969965515467715004349530801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (170 : Int) - 169 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2161027214480150693971994969965515467715004349530801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G039082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G039082P08LogDown_exact : rdn (q11EdgeS005G039082P08LogArgument / pow2z q11EdgeS005G039082P08LogK) = q11EdgeS005G039082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G039082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P08LogArgument = N3.frac (2161027214480150693971994969965515467715004349530801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2204824254034146536786458268239058333265840050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2161027214480150693971994969965515467715004349530801 : Int) * 1 * (2204824254034146536786458268239058333265840050000000 : Int) = (2161027214480150693971994969965515467715004349530801 : Int) * 1102412127017073268393229134119529166632920025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P08LogArgument / pow2z q11EdgeS005G039082P08LogK) = N3.frac (2161027214480150693971994969965515467715004349530801) (2204824254034146536786458268239058333265840050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2204824254034146536786458268239058333265840050000000 : Nat) := by decide +kernel
  have hInt17 : (1077670724056 : Int) * 2204824254034146536786458268239058333265840050000000 ≤ (2161027214480150693971994969965515467715004349530801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2161027214480150693971994969965515467715004349530801 : Int) * 1099511627776 < ((1077670724056 : Int)+1) * 2204824254034146536786458268239058333265840050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G039082P08LogArgument / pow2z q11EdgeS005G039082P08LogK)) = N3.frac (1077670724056) 1099511627776 := root129_rdn_cert (1077670724056 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082P08LogDown = N3.frac (134708840507) (137438953472) := by simp only [q11EdgeS005G039082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1077670724056 : Int) * 137438953472 = (134708840507 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G039082P08LogArgument / pow2z q11EdgeS005G039082P08LogK)) = q11EdgeS005G039082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082P08LogUp_exact : rup (q11EdgeS005G039082P08LogArgument / pow2z q11EdgeS005G039082P08LogK) = q11EdgeS005G039082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G039082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P08LogArgument = N3.frac (2161027214480150693971994969965515467715004349530801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2204824254034146536786458268239058333265840050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2161027214480150693971994969965515467715004349530801 : Int) * 1 * (2204824254034146536786458268239058333265840050000000 : Int) = (2161027214480150693971994969965515467715004349530801 : Int) * 1102412127017073268393229134119529166632920025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P08LogArgument / pow2z q11EdgeS005G039082P08LogK) = N3.frac (2161027214480150693971994969965515467715004349530801) (2204824254034146536786458268239058333265840050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2204824254034146536786458268239058333265840050000000 : Nat) := by decide +kernel
  have hInt17 : ((1077670724057 : Int)-1) * 2204824254034146536786458268239058333265840050000000 < (2161027214480150693971994969965515467715004349530801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2161027214480150693971994969965515467715004349530801 : Int) * 1099511627776 ≤ (1077670724057 : Int) * 2204824254034146536786458268239058333265840050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G039082P08LogArgument / pow2z q11EdgeS005G039082P08LogK)) = N3.frac (1077670724057) 1099511627776 := root129_rup_cert (1077670724057 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082P08LogUp = N3.frac (1077670724057) (1099511627776) := by simp only [q11EdgeS005G039082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1077670724057 : Int) * 1099511627776 = (1077670724057 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G039082P08LogArgument / pow2z q11EdgeS005G039082P08LogK)) = q11EdgeS005G039082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082P08LogY_exact : logCoordinate q11EdgeS005G039082P08LogDown = q11EdgeS005G039082P08LogY := by
  have hBridge1 : q11EdgeS005G039082P08LogDown = N3.frac (134708840507) (137438953472) := by simp only [q11EdgeS005G039082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((134708840507 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-2730112965 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082P08LogDown - (1 : Rat)) = N3.frac (-2730112965) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((134708840507 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (272147793979 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P08LogDown + (1 : Rat)) = N3.frac (272147793979) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-2730112965 : Int) * 137438953472 * (272147793979 : Int) = (-2730112965 : Int) * 137438953472 * (272147793979 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082P08LogDown - (1 : Rat)) / (q11EdgeS005G039082P08LogDown + (1 : Rat))) = N3.frac (-2730112965) (272147793979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082P08LogDown = ((q11EdgeS005G039082P08LogDown - (1 : Rat)) / (q11EdgeS005G039082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082P08LogDown = N3.frac (-2730112965) (272147793979) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-2730112965 : Int) * 272147793979 = (-2730112965 : Int) * 272147793979 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082P08LogDown = q11EdgeS005G039082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082P08LogH0 : Rat := ((171614301579386046015222322536754709466052600655829300848723554224793677014505370499828411506024979772406247123384252 : Rat) / 171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477)
def q11EdgeS005G039082P08LogH1 : Rat := ((2317157188224691754880692777157658539603173699546929710829588296380048871729330856138012995917 : Rat) / 6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391)
def q11EdgeS005G039082P08LogH2 : Rat := ((31286058601489597488644041686885145805119834136359089689033576094308192 : Rat) / 156419048324973722000267491097235606327735333029584942123187783341816585)
def q11EdgeS005G039082P08LogH3 : Rat := ((60345647690815977266266784919316566055780139591 : Rat) / 422386470026621655693498771415980428589694903037)
def q11EdgeS005G039082P08LogH4 : Rat := ((814775721095213464997876 : Rat) / 7332377754995986636591659)
def q11EdgeS005G039082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P08LogP1 : Rat := ((7453516801661091225 : Rat) / 74064421767636228652441)
def q11EdgeS005G039082P08LogP2 : Rat := ((55554912712644182706499384057772000625 : Rat) / 5485538571774307216798685343064680890775258481)
def q11EdgeS005G039082P08LogP3 : Rat := ((414079475318508766237776826705318654554317963288882015625 : Rat) / 406283242402529148052642834018793782669442423453467382138150086602121)
def q11EdgeS005G039082P08LogP4 : Rat := ((3086348326509514223004721364181928591422555929824449211357834056215000390625 : Rat) / 30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361)
def q11EdgeS005G039082P08LogP5 : Rat := ((23004149107417255743463026122094758804180987408674771169705475325055318309314893862238759765625 : Rat) / 2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201)
def q11EdgeS005G039082P08LogP6 : Rat := ((171461811880051510514720541308919419742268282359262404145940562656166026844729569775598287480621162701562744140625 : Rat) / 165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641)
theorem q11EdgeS005G039082P08LogH6_exact : hsum (q11EdgeS005G039082P08LogY ^ 2) 6 0 = q11EdgeS005G039082P08LogH6 := by
  have hBridge1 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge8 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082P08LogH5_exact : hsum (q11EdgeS005G039082P08LogY ^ 2) 5 1 = q11EdgeS005G039082P08LogH5 := by
  have hBridge1 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge8 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7453516801661091225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 74064421767636228652441 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH6)) = q11EdgeS005G039082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 5 0 q11EdgeS005G039082P08LogH6 q11EdgeS005G039082P08LogH5 q11EdgeS005G039082P08LogH6_exact hBridge32
theorem q11EdgeS005G039082P08LogH4_exact : hsum (q11EdgeS005G039082P08LogY ^ 2) 4 2 = q11EdgeS005G039082P08LogH4 := by
  have hBridge1 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge8 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P08LogH4 = N3.frac (814775721095213464997876) (7332377754995986636591659) := by simp only [q11EdgeS005G039082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (814708639443998515176851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7453516801661091225 : Int) * (1 : Int) * (814708639443998515176851 : Int) = (7453516801661091225 : Int) * 74064421767636228652441 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH5) = N3.frac (7453516801661091225) (814708639443998515176851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (814708639443998515176851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7332377754995986636591659 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 814708639443998515176851 + (7453516801661091225 : Int) * 9) * (7332377754995986636591659 : Int) = (814775721095213464997876 : Int) * 9 * 814708639443998515176851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH5)) = N3.frac (814775721095213464997876) (7332377754995986636591659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7332377754995986636591659 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7332377754995986636591659 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (814775721095213464997876 : Int) * 7332377754995986636591659 = (814775721095213464997876 : Int) * 7332377754995986636591659 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH5)) = q11EdgeS005G039082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 4 1 q11EdgeS005G039082P08LogH5 q11EdgeS005G039082P08LogH4 q11EdgeS005G039082P08LogH5_exact hBridge32
theorem q11EdgeS005G039082P08LogH3_exact : hsum (q11EdgeS005G039082P08LogY ^ 2) 3 3 = q11EdgeS005G039082P08LogH3 := by
  have hBridge1 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge8 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P08LogH3 = N3.frac (60345647690815977266266784919316566055780139591) (422386470026621655693498771415980428589694903037) := by simp only [q11EdgeS005G039082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P08LogH4 = N3.frac (814775721095213464997876) (7332377754995986636591659) := by simp only [q11EdgeS005G039082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7332377754995986636591659 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (60340924289517379384785538773711489798527843291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7453516801661091225 : Int) * (814775721095213464997876 : Int) * (60340924289517379384785538773711489798527843291 : Int) = (674771614085411640178020800725179607470900 : Int) * 74064421767636228652441 * 7332377754995986636591659 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH4) = N3.frac (674771614085411640178020800725179607470900) (60340924289517379384785538773711489798527843291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60340924289517379384785538773711489798527843291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (422386470026621655693498771415980428589694903037 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 60340924289517379384785538773711489798527843291 + (674771614085411640178020800725179607470900 : Int) * 7) * (422386470026621655693498771415980428589694903037 : Int) = (60345647690815977266266784919316566055780139591 : Int) * 7 * 60340924289517379384785538773711489798527843291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH4)) = N3.frac (60345647690815977266266784919316566055780139591) (422386470026621655693498771415980428589694903037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422386470026621655693498771415980428589694903037 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (422386470026621655693498771415980428589694903037 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60345647690815977266266784919316566055780139591 : Int) * 422386470026621655693498771415980428589694903037 = (60345647690815977266266784919316566055780139591 : Int) * 422386470026621655693498771415980428589694903037 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH4)) = q11EdgeS005G039082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 3 2 q11EdgeS005G039082P08LogH4 q11EdgeS005G039082P08LogH3 q11EdgeS005G039082P08LogH4_exact hBridge32
theorem q11EdgeS005G039082P08LogH2_exact : hsum (q11EdgeS005G039082P08LogY ^ 2) 2 4 = q11EdgeS005G039082P08LogH2 := by
  have hBridge1 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge8 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P08LogH2 = N3.frac (31286058601489597488644041686885145805119834136359089689033576094308192) (156419048324973722000267491097235606327735333029584942123187783341816585) := by simp only [q11EdgeS005G039082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P08LogH3 = N3.frac (60345647690815977266266784919316566055780139591) (422386470026621655693498771415980428589694903037) := by simp only [q11EdgeS005G039082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (422386470026621655693498771415980428589694903037 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31283809664994744400053498219447121265547066605916988424637556668363317 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7453516801661091225 : Int) * (60345647690815977266266784919316566055780139591 : Int) * (31283809664994744400053498219447121265547066605916988424637556668363317 : Int) = (449787298970617718108693487604907914553506088420252879203885188975 : Int) * 74064421767636228652441 * 422386470026621655693498771415980428589694903037 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH3) = N3.frac (449787298970617718108693487604907914553506088420252879203885188975) (31283809664994744400053498219447121265547066605916988424637556668363317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31283809664994744400053498219447121265547066605916988424637556668363317 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (156419048324973722000267491097235606327735333029584942123187783341816585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31283809664994744400053498219447121265547066605916988424637556668363317 + (449787298970617718108693487604907914553506088420252879203885188975 : Int) * 5) * (156419048324973722000267491097235606327735333029584942123187783341816585 : Int) = (31286058601489597488644041686885145805119834136359089689033576094308192 : Int) * 5 * 31283809664994744400053498219447121265547066605916988424637556668363317 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH3)) = N3.frac (31286058601489597488644041686885145805119834136359089689033576094308192) (156419048324973722000267491097235606327735333029584942123187783341816585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156419048324973722000267491097235606327735333029584942123187783341816585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (156419048324973722000267491097235606327735333029584942123187783341816585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31286058601489597488644041686885145805119834136359089689033576094308192 : Int) * 156419048324973722000267491097235606327735333029584942123187783341816585 = (31286058601489597488644041686885145805119834136359089689033576094308192 : Int) * 156419048324973722000267491097235606327735333029584942123187783341816585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH3)) = q11EdgeS005G039082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 2 3 q11EdgeS005G039082P08LogH3 q11EdgeS005G039082P08LogH2 q11EdgeS005G039082P08LogH3_exact hBridge32
theorem q11EdgeS005G039082P08LogH1_exact : hsum (q11EdgeS005G039082P08LogY ^ 2) 1 5 = q11EdgeS005G039082P08LogH1 := by
  have hBridge1 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge8 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P08LogH1 = N3.frac (2317157188224691754880692777157658539603173699546929710829588296380048871729330856138012995917) (6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391) := by simp only [q11EdgeS005G039082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P08LogH2 = N3.frac (31286058601489597488644041686885145805119834136359089689033576094308192) (156419048324973722000267491097235606327735333029584942123187783341816585) := by simp only [q11EdgeS005G039082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (156419048324973722000267491097235606327735333029584942123187783341816585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2317017273526625381150304007367908379145939581953112733180155928336540204042072705711906906797 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7453516801661091225 : Int) * (31286058601489597488644041686885145805119834136359089689033576094308192 : Int) * (2317017273526625381150304007367908379145939581953112733180155928336540204042072705711906906797 : Int) = (46638232688791243462923263250053485744705864605659216477456014502889229086050142035363040 : Int) * 74064421767636228652441 * 156419048324973722000267491097235606327735333029584942123187783341816585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH2) = N3.frac (46638232688791243462923263250053485744705864605659216477456014502889229086050142035363040) (2317017273526625381150304007367908379145939581953112733180155928336540204042072705711906906797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2317017273526625381150304007367908379145939581953112733180155928336540204042072705711906906797 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2317017273526625381150304007367908379145939581953112733180155928336540204042072705711906906797 + (46638232688791243462923263250053485744705864605659216477456014502889229086050142035363040 : Int) * 3) * (6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391 : Int) = (2317157188224691754880692777157658539603173699546929710829588296380048871729330856138012995917 : Int) * 3 * 2317017273526625381150304007367908379145939581953112733180155928336540204042072705711906906797 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH2)) = N3.frac (2317157188224691754880692777157658539603173699546929710829588296380048871729330856138012995917) (6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2317157188224691754880692777157658539603173699546929710829588296380048871729330856138012995917 : Int) * 6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391 = (2317157188224691754880692777157658539603173699546929710829588296380048871729330856138012995917 : Int) * 6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH2)) = q11EdgeS005G039082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 1 4 q11EdgeS005G039082P08LogH2 q11EdgeS005G039082P08LogH1 q11EdgeS005G039082P08LogH2_exact hBridge32
theorem q11EdgeS005G039082P08LogH0_exact : hsum (q11EdgeS005G039082P08LogY ^ 2) 0 6 = q11EdgeS005G039082P08LogH0 := by
  have hBridge1 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge8 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P08LogH0 = N3.frac (171614301579386046015222322536754709466052600655829300848723554224793677014505370499828411506024979772406247123384252) (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477) := by simp only [q11EdgeS005G039082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P08LogH1 = N3.frac (2317157188224691754880692777157658539603173699546929710829588296380048871729330856138012995917) (6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391) := by simp only [q11EdgeS005G039082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7453516801661091225 : Int) * (2317157188224691754880692777157658539603173699546929710829588296380048871729330856138012995917 : Int) * (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 : Int) = (5756990011507503880710144804181811289217729181524113267518556574167630013245070344961268347979427227351229842775 : Int) * 74064421767636228652441 * 6951051820579876143450912022103725137437818745859338199540467785009620612126218117135720720391 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH1) = N3.frac (5756990011507503880710144804181811289217729181524113267518556574167630013245070344961268347979427227351229842775) (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 + (5756990011507503880710144804181811289217729181524113267518556574167630013245070344961268347979427227351229842775 : Int) * 1) * (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 : Int) = (171614301579386046015222322536754709466052600655829300848723554224793677014505370499828411506024979772406247123384252 : Int) * 1 * 171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH1)) = N3.frac (171614301579386046015222322536754709466052600655829300848723554224793677014505370499828411506024979772406247123384252) (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (171614301579386046015222322536754709466052600655829300848723554224793677014505370499828411506024979772406247123384252 : Int) * 171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 = (171614301579386046015222322536754709466052600655829300848723554224793677014505370499828411506024979772406247123384252 : Int) * 171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P08LogY ^ 2) * q11EdgeS005G039082P08LogH1)) = q11EdgeS005G039082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 0 5 q11EdgeS005G039082P08LogH1 q11EdgeS005G039082P08LogH0 q11EdgeS005G039082P08LogH1_exact hBridge32
theorem q11EdgeS005G039082P08LogP0_exact : (q11EdgeS005G039082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P08LogP0 := by
  have hBridge1 : q11EdgeS005G039082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082P08LogP1_exact : (q11EdgeS005G039082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P08LogP1 := by
  have hBridge1 : q11EdgeS005G039082P08LogP1 = N3.frac (7453516801661091225) (74064421767636228652441) := by simp only [q11EdgeS005G039082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge10 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7453516801661091225 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 1 * 74064421767636228652441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P08LogP0 * (q11EdgeS005G039082P08LogY ^ 2)) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7453516801661091225 : Int) * 74064421767636228652441 = (7453516801661091225 : Int) * 74064421767636228652441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P08LogP0 * (q11EdgeS005G039082P08LogY ^ 2)) = q11EdgeS005G039082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 0 q11EdgeS005G039082P08LogP0 q11EdgeS005G039082P08LogP1 q11EdgeS005G039082P08LogP0_exact hBridge19
theorem q11EdgeS005G039082P08LogP2_exact : (q11EdgeS005G039082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P08LogP2 := by
  have hBridge1 : q11EdgeS005G039082P08LogP2 = N3.frac (55554912712644182706499384057772000625) (5485538571774307216798685343064680890775258481) := by simp only [q11EdgeS005G039082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P08LogP1 = N3.frac (7453516801661091225) (74064421767636228652441) := by simp only [q11EdgeS005G039082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge10 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge9.trans hBridge8
  have hInt11 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5485538571774307216798685343064680890775258481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7453516801661091225 : Int) * (7453516801661091225 : Int) * (5485538571774307216798685343064680890775258481 : Int) = (55554912712644182706499384057772000625 : Int) * 74064421767636228652441 * 74064421767636228652441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P08LogP1 * (q11EdgeS005G039082P08LogY ^ 2)) = N3.frac (55554912712644182706499384057772000625) (5485538571774307216798685343064680890775258481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5485538571774307216798685343064680890775258481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5485538571774307216798685343064680890775258481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55554912712644182706499384057772000625 : Int) * 5485538571774307216798685343064680890775258481 = (55554912712644182706499384057772000625 : Int) * 5485538571774307216798685343064680890775258481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P08LogP1 * (q11EdgeS005G039082P08LogY ^ 2)) = q11EdgeS005G039082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 1 q11EdgeS005G039082P08LogP1 q11EdgeS005G039082P08LogP2 q11EdgeS005G039082P08LogP1_exact hBridge19
theorem q11EdgeS005G039082P08LogP3_exact : (q11EdgeS005G039082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P08LogP3 := by
  have hBridge1 : q11EdgeS005G039082P08LogP3 = N3.frac (414079475318508766237776826705318654554317963288882015625) (406283242402529148052642834018793782669442423453467382138150086602121) := by simp only [q11EdgeS005G039082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P08LogP2 = N3.frac (55554912712644182706499384057772000625) (5485538571774307216798685343064680890775258481) := by simp only [q11EdgeS005G039082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge10 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge9.trans hBridge8
  have hInt11 : (5485538571774307216798685343064680890775258481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (406283242402529148052642834018793782669442423453467382138150086602121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55554912712644182706499384057772000625 : Int) * (7453516801661091225 : Int) * (406283242402529148052642834018793782669442423453467382138150086602121 : Int) = (414079475318508766237776826705318654554317963288882015625 : Int) * 5485538571774307216798685343064680890775258481 * 74064421767636228652441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P08LogP2 * (q11EdgeS005G039082P08LogY ^ 2)) = N3.frac (414079475318508766237776826705318654554317963288882015625) (406283242402529148052642834018793782669442423453467382138150086602121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (406283242402529148052642834018793782669442423453467382138150086602121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (406283242402529148052642834018793782669442423453467382138150086602121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (414079475318508766237776826705318654554317963288882015625 : Int) * 406283242402529148052642834018793782669442423453467382138150086602121 = (414079475318508766237776826705318654554317963288882015625 : Int) * 406283242402529148052642834018793782669442423453467382138150086602121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P08LogP2 * (q11EdgeS005G039082P08LogY ^ 2)) = q11EdgeS005G039082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 2 q11EdgeS005G039082P08LogP2 q11EdgeS005G039082P08LogP3 q11EdgeS005G039082P08LogP2_exact hBridge19
theorem q11EdgeS005G039082P08LogP4_exact : (q11EdgeS005G039082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P08LogP4 := by
  have hBridge1 : q11EdgeS005G039082P08LogP4 = N3.frac (3086348326509514223004721364181928591422555929824449211357834056215000390625) (30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361) := by simp only [q11EdgeS005G039082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P08LogP3 = N3.frac (414079475318508766237776826705318654554317963288882015625) (406283242402529148052642834018793782669442423453467382138150086602121) := by simp only [q11EdgeS005G039082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge10 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge9.trans hBridge8
  have hInt11 : (406283242402529148052642834018793782669442423453467382138150086602121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (414079475318508766237776826705318654554317963288882015625 : Int) * (7453516801661091225 : Int) * (30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361 : Int) = (3086348326509514223004721364181928591422555929824449211357834056215000390625 : Int) * 406283242402529148052642834018793782669442423453467382138150086602121 * 74064421767636228652441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P08LogP3 * (q11EdgeS005G039082P08LogY ^ 2)) = N3.frac (3086348326509514223004721364181928591422555929824449211357834056215000390625) (30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3086348326509514223004721364181928591422555929824449211357834056215000390625 : Int) * 30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361 = (3086348326509514223004721364181928591422555929824449211357834056215000390625 : Int) * 30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P08LogP3 * (q11EdgeS005G039082P08LogY ^ 2)) = q11EdgeS005G039082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 3 q11EdgeS005G039082P08LogP3 q11EdgeS005G039082P08LogP4 q11EdgeS005G039082P08LogP3_exact hBridge19
theorem q11EdgeS005G039082P08LogP5_exact : (q11EdgeS005G039082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P08LogP5 := by
  have hBridge1 : q11EdgeS005G039082P08LogP5 = N3.frac (23004149107417255743463026122094758804180987408674771169705475325055318309314893862238759765625) (2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201) := by simp only [q11EdgeS005G039082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P08LogP4 = N3.frac (3086348326509514223004721364181928591422555929824449211357834056215000390625) (30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361) := by simp only [q11EdgeS005G039082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge10 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge9.trans hBridge8
  have hInt11 : (30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3086348326509514223004721364181928591422555929824449211357834056215000390625 : Int) * (7453516801661091225 : Int) * (2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201 : Int) = (23004149107417255743463026122094758804180987408674771169705475325055318309314893862238759765625 : Int) * 30091133422423706248705246848933875053843371194196269262079947121253768883663281892362427361 * 74064421767636228652441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P08LogP4 * (q11EdgeS005G039082P08LogY ^ 2)) = N3.frac (23004149107417255743463026122094758804180987408674771169705475325055318309314893862238759765625) (2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23004149107417255743463026122094758804180987408674771169705475325055318309314893862238759765625 : Int) * 2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201 = (23004149107417255743463026122094758804180987408674771169705475325055318309314893862238759765625 : Int) * 2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P08LogP4 * (q11EdgeS005G039082P08LogY ^ 2)) = q11EdgeS005G039082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 4 q11EdgeS005G039082P08LogP4 q11EdgeS005G039082P08LogP5 q11EdgeS005G039082P08LogP4_exact hBridge19
theorem q11EdgeS005G039082P08LogP6_exact : (q11EdgeS005G039082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P08LogP6 := by
  have hBridge1 : q11EdgeS005G039082P08LogP6 = N3.frac (171461811880051510514720541308919419742268282359262404145940562656166026844729569775598287480621162701562744140625) (165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641) := by simp only [q11EdgeS005G039082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P08LogP5 = N3.frac (23004149107417255743463026122094758804180987408674771169705475325055318309314893862238759765625) (2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201) := by simp only [q11EdgeS005G039082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge10 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge9.trans hBridge8
  have hInt11 : (2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23004149107417255743463026122094758804180987408674771169705475325055318309314893862238759765625 : Int) * (7453516801661091225 : Int) * (165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641 : Int) = (171461811880051510514720541308919419742268282359262404145940562656166026844729569775598287480621162701562744140625 : Int) * 2228682397264604396251189771324032826685238739307113983577351112574279342655741888694590262826974030456868777838201 * 74064421767636228652441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P08LogP5 * (q11EdgeS005G039082P08LogY ^ 2)) = N3.frac (171461811880051510514720541308919419742268282359262404145940562656166026844729569775598287480621162701562744140625) (165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (171461811880051510514720541308919419742268282359262404145940562656166026844729569775598287480621162701562744140625 : Int) * 165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641 = (171461811880051510514720541308919419742268282359262404145940562656166026844729569775598287480621162701562744140625 : Int) * 165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P08LogP5 * (q11EdgeS005G039082P08LogY ^ 2)) = q11EdgeS005G039082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08LogY ^ 2) 5 q11EdgeS005G039082P08LogP5 q11EdgeS005G039082P08LogP6 q11EdgeS005G039082P08LogP5_exact hBridge19
def q11EdgeS005G039082P08LogPositive : QI := ⟨((370031319491 : Rat) / 549755813888), ((92507829873 : Rat) / 137438953472)⟩
theorem q11EdgeS005G039082P08LogPositive_exact : logPos q11EdgeS005G039082P08LogArgument q11EdgeS005G039082P08LogK = q11EdgeS005G039082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082P08LogArgument q11EdgeS005G039082P08LogK q11EdgeS005G039082P08LogDown q11EdgeS005G039082P08LogUp q11EdgeS005G039082P08LogY q11EdgeS005G039082P08LogH0 q11EdgeS005G039082P08LogP6 q11EdgeS005G039082P08LogPositive
    q11EdgeS005G039082P08LogDown_exact q11EdgeS005G039082P08LogUp_exact q11EdgeS005G039082P08LogY_exact q11EdgeS005G039082P08LogH0_exact q11EdgeS005G039082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P08LogDown = N3.frac (134708840507) (137438953472) := by simp only [q11EdgeS005G039082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P08LogUp = N3.frac (1077670724057) (1099511627776) := by simp only [q11EdgeS005G039082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P08LogY = N3.frac (-2730112965) (272147793979) := by simp only [q11EdgeS005G039082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082P08LogH0 = N3.frac (171614301579386046015222322536754709466052600655829300848723554224793677014505370499828411506024979772406247123384252) (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477) := by simp only [q11EdgeS005G039082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082P08LogP6 = N3.frac (171461811880051510514720541308919419742268282359262404145940562656166026844729569775598287480621162701562744140625) (165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641) := by simp only [q11EdgeS005G039082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (134708840507 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (272147793979 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-2730112965 : Int) * 1 < (0 : Int) * 272147793979 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G039082P08LogY) = N3.frac (2730112965) (272147793979) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2730112965) (272147793979))
  have hInt18 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-2730112965 : Int) * (171614301579386046015222322536754709466052600655829300848723554224793677014505370499828411506024979772406247123384252 : Int) * (46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983 : Int) = (-468526429721301820966245050115005721338078432422447077073985679089989742067323605063710076527953972890509044518545301062027180 : Int) * 272147793979 * 171608544589374538511341612391950527654763382926647776735456035668219509384492125429483450237677000345178895893541477 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogH0) = N3.frac (-468526429721301820966245050115005721338078432422447077073985679089989742067323605063710076527953972890509044518545301062027180) (46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-468526429721301820966245050115005721338078432422447077073985679089989742067323605063710076527953972890509044518545301062027180 : Int) * (46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983 : Int) = (-937052859442603641932490100230011442676156864844894154147971358179979484134647210127420153055907945781018089037090602124054360 : Int) * 1 * 46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogH0)) = N3.frac (-937052859442603641932490100230011442676156864844894154147971358179979484134647210127420153055907945781018089037090602124054360) (46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44922367643269549682092619310398350650534362078449656628040931063223295513726447285424379409059777502249719171451820987042200894685424548466352282539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2730112965 : Int) * (171461811880051510514720541308919419742268282359262404145940562656166026844729569775598287480621162701562744140625 : Int) * (44922367643269549682092619310398350650534362078449656628040931063223295513726447285424379409059777502249719171451820987042200894685424548466352282539 : Int) = (468110115616119653724072373179298977978643596177303077395902082226993707081334240363233025282641022544910873539298095703125 : Int) * 272147793979 * 165066073057112258702681149578433308159321186890809048971192179098164327853371826965259868229283661711638478566525617462617532227361698641 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) = N3.frac (468110115616119653724072373179298977978643596177303077395902082226993707081334240363233025282641022544910873539298095703125) (44922367643269549682092619310398350650534362078449656628040931063223295513726447285424379409059777502249719171451820987042200894685424548466352282539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (272147793979 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-2730112965 : Int) * (-2730112965 : Int) * (74064421767636228652441 : Int) = (7453516801661091225 : Int) * 272147793979 * 272147793979 := by decide +kernel
  have hBridge37 : (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) = N3.frac (7453516801661091225) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G039082P08LogY ^ 2) = (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogY) := pow_two q11EdgeS005G039082P08LogY
  have hBridge39 : (q11EdgeS005G039082P08LogY ^ 2) = N3.frac (7453516801661091225) (74064421767636228652441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 74064421767636228652441 - (7453516801661091225 : Int) * 1) * (74064421767636228652441 : Int) = (74056968250834567561216 : Int) * 1 * 74064421767636228652441 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2)) = N3.frac (74056968250834567561216) (74064421767636228652441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (44922367643269549682092619310398350650534362078449656628040931063223295513726447285424379409059777502249719171451820987042200894685424548466352282539 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (74064421767636228652441 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (44917846854286008114403552791006804467254238942822107355362357573505486290707801770660702609670824247097992489102841997729372739973630581700783243264 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (74056968250834567561216 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (468110115616119653724072373179298977978643596177303077395902082226993707081334240363233025282641022544910873539298095703125 : Int) * 74064421767636228652441 * (44917846854286008114403552791006804467254238942822107355362357573505486290707801770660702609670824247097992489102841997729372739973630581700783243264 : Int) = (468110115616119653724072373179298977978643596177303077395902082226993707081334240363233025282641022544910873539298095703125 : Int) * 44922367643269549682092619310398350650534362078449656628040931063223295513726447285424379409059777502249719171451820987042200894685424548466352282539 * (74056968250834567561216 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) / ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2))) = N3.frac (468110115616119653724072373179298977978643596177303077395902082226993707081334240363233025282641022544910873539298095703125) (44917846854286008114403552791006804467254238942822107355362357573505486290707801770660702609670824247097992489102841997729372739973630581700783243264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (44917846854286008114403552791006804467254238942822107355362357573505486290707801770660702609670824247097992489102841997729372739973630581700783243264 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (22458923427143004057201776395503402233627119471411053677681178786752743145353900885330351304835412123548996244551420998864686369986815290850391621632 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (468110115616119653724072373179298977978643596177303077395902082226993707081334240363233025282641022544910873539298095703125 : Int) * (22458923427143004057201776395503402233627119471411053677681178786752743145353900885330351304835412123548996244551420998864686369986815290850391621632 : Int) = (468110115616119653724072373179298977978643596177303077395902082226993707081334240363233025282641022544910873539298095703125 : Int) * 1 * 44917846854286008114403552791006804467254238942822107355362357573505486290707801770660702609670824247097992489102841997729372739973630581700783243264 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) / ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2)))) = N3.frac (468110115616119653724072373179298977978643596177303077395902082226993707081334240363233025282641022544910873539298095703125) (22458923427143004057201776395503402233627119471411053677681178786752743145353900885330351304835412123548996244551420998864686369986815290850391621632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G039082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G039082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G039082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G039082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1077670724057 : Int) * 137438953472 - (134708840507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G039082P08LogUp - q11EdgeS005G039082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1077670724056 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (134708840507 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (1077670724056 : Int) = (1 : Int) * 1099511627776 * (134708840507 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P08LogUp - q11EdgeS005G039082P08LogDown) / q11EdgeS005G039082P08LogDown) = N3.frac (1) (1077670724056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (22458923427143004057201776395503402233627119471411053677681178786752743145353900885330351304835412123548996244551420998864686369986815290850391621632 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-937052859442603641932490100230011442676156864844894154147971358179979484134647210127420153055907945781018089037090602124054360 : Int) * 22458923427143004057201776395503402233627119471411053677681178786752743145353900885330351304835412123548996244551420998864686369986815290850391621632 - (468110115616119653724072373179298977978643596177303077395902082226993707081334240363233025282641022544910873539298095703125 : Int) * 46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983) * (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 : Int) = (-34697646930547322263782176521853998983047270764674675589777294613047428686837475412374630986313492537423116277196222971772606832825650044311074991505 : Int) * 46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983 * 22458923427143004057201776395503402233627119471411053677681178786752743145353900885330351304835412123548996244551420998864686369986815290850391621632 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) / ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2))))) = N3.frac (-34697646930547322263782176521853998983047270764674675589777294613047428686837475412374630986313492537423116277196222971772606832825650044311074991505) (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G039082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-34697646930547322263782176521853998983047270764674675589777294613047428686837475412374630986313492537423116277196222971772606832825650044311074991505 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664) * (824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000 : Int) = (555032487329728722010380064059368701562021350234829617950734950881345778504678017888654083910381790759449574756099019769616642683502319639862697614912168083695081019 : Int) * 1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) / ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2))))) + ((q11EdgeS005G039082P08LogK : Rat) * L2.lo)) = N3.frac (555032487329728722010380064059368701562021350234829617950734950881345778504678017888654083910381790759449574756099019769616642683502319639862697614912168083695081019) (824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (22458923427143004057201776395503402233627119471411053677681178786752743145353900885330351304835412123548996244551420998864686369986815290850391621632 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-937052859442603641932490100230011442676156864844894154147971358179979484134647210127420153055907945781018089037090602124054360 : Int) * 22458923427143004057201776395503402233627119471411053677681178786752743145353900885330351304835412123548996244551420998864686369986815290850391621632 + (468110115616119653724072373179298977978643596177303077395902082226993707081334240363233025282641022544910873539298095703125 : Int) * 46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983) * (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 : Int) = (-34697646930547322263782104432896194100620597257529205977734685901933617382163556443453968029282602011950100339310329445055134916551124992404336710255 : Int) * 46702886837945137059252798484134225598148887174714425212099278379646678637719220048930888907673418873486458045534214999287366983 * 22458923427143004057201776395503402233627119471411053677681178786752743145353900885330351304835412123548996244551420998864686369986815290850391621632 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) / ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2))))) = N3.frac (-34697646930547322263782104432896194100620597257529205977734685901933617382163556443453968029282602011950100339310329445055134916551124992404336710255) (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1077670724056 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-34697646930547322263782104432896194100620597257529205977734685901933617382163556443453968029282602011950100339310329445055134916551124992404336710255 : Int) * 1077670724056 + (1 : Int) * 1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664) * (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 : Int) = (-34697646928942623290999998708802367031133918266982521909301147546530383268997297589181760972156316510968768359229261454619570658383349756420855206511 : Int) * 1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 * 1077670724056 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) / ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2))))) + ((q11EdgeS005G039082P08LogUp - q11EdgeS005G039082P08LogDown) / q11EdgeS005G039082P08LogDown)) = N3.frac (-34697646928942623290999998708802367031133918266982521909301147546530383268997297589181760972156316510968768359229261454619570658383349756420855206511) (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G039082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-34697646928942623290999998708802367031133918266982521909301147546530383268997297589181760972156316510968768359229261454619570658383349756420855206511 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664) * (824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000 : Int) = (555032487330493902109157603749835412255532306655797633455793923843637351338226386623859176930033883881276120933218889121321387444622524424638813335414537381388085701 : Int) * 1729337103890011312404536782453761971989288199298651133181450766579961222192250368170437050472326733513272710830459416912580850488984777395480154865664 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) / ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2))))) + ((q11EdgeS005G039082P08LogUp - q11EdgeS005G039082P08LogDown) / q11EdgeS005G039082P08LogDown)) + ((q11EdgeS005G039082P08LogK : Rat) * L2.hi)) = N3.frac (555032487330493902109157603749835412255532306655797633455793923843637351338226386623859176930033883881276120933218889121321387444622524424638813335414537381388085701) (824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (740062638982 : Int) * 824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000 ≤ (555032487329728722010380064059368701562021350234829617950734950881345778504678017888654083910381790759449574756099019769616642683502319639862697614912168083695081019 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (555032487329728722010380064059368701562021350234829617950734950881345778504678017888654083910381790759449574756099019769616642683502319639862697614912168083695081019 : Int) * 1099511627776 < ((740062638982 : Int)+1) * 824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) / ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2))))) + ((q11EdgeS005G039082P08LogK : Rat) * L2.lo))) = N3.frac (740062638982) 1099511627776 := root129_rdn_cert (740062638982 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((740062638984 : Int)-1) * 824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000 < (555032487330493902109157603749835412255532306655797633455793923843637351338226386623859176930033883881276120933218889121321387444622524424638813335414537381388085701 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (555032487330493902109157603749835412255532306655797633455793923843637351338226386623859176930033883881276120933218889121321387444622524424638813335414537381388085701 : Int) * 1099511627776 ≤ (740062638984 : Int) * 824612190194135338022488013483887659067768191956830565062260993280392275901913818440645718799746863133083682456235607582369256252758396814098432000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) / ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2))))) + ((q11EdgeS005G039082P08LogUp - q11EdgeS005G039082P08LogDown) / q11EdgeS005G039082P08LogDown)) + ((q11EdgeS005G039082P08LogK : Rat) * L2.hi))) = N3.frac (740062638984) 1099511627776 := root129_rup_cert (740062638984 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G039082P08LogPositive.lo = N3.frac (370031319491) (549755813888) := by simp only [q11EdgeS005G039082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G039082P08LogPositive.hi = N3.frac (92507829873) (137438953472) := by simp only [q11EdgeS005G039082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (740062638982 : Int) * 549755813888 = (370031319491 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) / ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2))))) + ((q11EdgeS005G039082P08LogK : Rat) * L2.lo))) = q11EdgeS005G039082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (740062638984 : Int) * 137438953472 = (92507829873 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G039082P08LogY * q11EdgeS005G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P08LogY) * q11EdgeS005G039082P08LogP6) / ((1 : Rat) - (q11EdgeS005G039082P08LogY ^ 2))))) + ((q11EdgeS005G039082P08LogUp - q11EdgeS005G039082P08LogDown) / q11EdgeS005G039082P08LogDown)) + ((q11EdgeS005G039082P08LogK : Rat) * L2.hi))) = q11EdgeS005G039082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G039082P08LogValue : QI := ⟨((370031319491 : Rat) / 549755813888), ((92507829873 : Rat) / 137438953472)⟩
theorem q11EdgeS005G039082P08LogValue_exact : logI q11EdgeS005G039082P08LogArgument = q11EdgeS005G039082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082P08LogArgument q11EdgeS005G039082P08LogK q11EdgeS005G039082P08LogPositive q11EdgeS005G039082P08LogValue q11EdgeS005G039082P08LogK_exact q11EdgeS005G039082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P08LogArgument = N3.frac (2161027214480150693971994969965515467715004349530801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (2161027214480150693971994969965515467715004349530801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P08LogPositive.lo = N3.frac (370031319491) (549755813888) := by simp only [q11EdgeS005G039082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082P08LogPositive.hi = N3.frac (92507829873) (137438953472) := by simp only [q11EdgeS005G039082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082P08LogValue.lo = N3.frac (370031319491) (549755813888) := by simp only [q11EdgeS005G039082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082P08LogValue.hi = N3.frac (92507829873) (137438953472) := by simp only [q11EdgeS005G039082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (370031319491 : Int) * 549755813888 = (370031319491 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P08LogPositive.lo = q11EdgeS005G039082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (92507829873 : Int) * 137438953472 = (92507829873 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082P08LogPositive.hi = q11EdgeS005G039082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082P08AtanMagnitude : Rat := ((46477486560856261481345849 : Rat) / 932983100370150000000000)
def q11EdgeS005G039082P08AtanReduced : Rat := ((932983100370150000000000 : Rat) / 46477486560856261481345849)
def q11EdgeS005G039082P08AtanRatio : Rat := ((932983100370150000000000 : Rat) / 46477486560856261481345849)
def q11EdgeS005G039082P08AtanDown : Rat := ((11035727653 : Rat) / 549755813888)
def q11EdgeS005G039082P08AtanUp : Rat := ((22071455307 : Rat) / 1099511627776)
def q11EdgeS005G039082P08AtanIndex : Nat := 0
theorem q11EdgeS005G039082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082P08AtanArgument = q11EdgeS005G039082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082P08AtanArgument = N3.frac (-46477486560856261481345849) (932983100370150000000000) := by simp only [q11EdgeS005G039082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-46477486560856261481345849 : Int) * 1 < (0 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G039082P08AtanArgument) = N3.frac (46477486560856261481345849) (932983100370150000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-46477486560856261481345849) (932983100370150000000000))
  have hBridge8 : q11EdgeS005G039082P08AtanMagnitude = N3.frac (46477486560856261481345849) (932983100370150000000000) := by simp only [q11EdgeS005G039082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (46477486560856261481345849 : Int) * 932983100370150000000000 = (46477486560856261481345849 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G039082P08AtanArgument) = q11EdgeS005G039082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G039082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082P08AtanMagnitude = q11EdgeS005G039082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G039082P08AtanMagnitude = N3.frac (46477486560856261481345849) (932983100370150000000000) := by simp only [q11EdgeS005G039082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 932983100370150000000000 < (46477486560856261481345849 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (46477486560856261481345849 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (46477486560856261481345849 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 932983100370150000000000 * (46477486560856261481345849 : Int) = (932983100370150000000000 : Int) * 1 * (46477486560856261481345849 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082P08AtanMagnitude) = N3.frac (932983100370150000000000) (46477486560856261481345849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082P08AtanReduced = N3.frac (932983100370150000000000) (46477486560856261481345849) := by simp only [q11EdgeS005G039082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (46477486560856261481345849 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (46477486560856261481345849 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (932983100370150000000000 : Int) * 46477486560856261481345849 = (932983100370150000000000 : Int) * 46477486560856261481345849 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082P08AtanMagnitude) = q11EdgeS005G039082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082P08AtanIndex_exact : atIdx q11EdgeS005G039082P08AtanReduced = q11EdgeS005G039082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G039082P08AtanReduced = N3.frac (932983100370150000000000) (46477486560856261481345849) := by simp only [q11EdgeS005G039082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (46477486560856261481345849 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (932983100370150000000000 : Int) * 8 < (1 : Int) * 46477486560856261481345849 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082P08AtanIndex]
theorem q11EdgeS005G039082P08AtanRatio_exact : (q11EdgeS005G039082P08AtanReduced - (q11EdgeS005G039082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082P08AtanReduced * ((q11EdgeS005G039082P08AtanIndex : Rat) / 4)) = q11EdgeS005G039082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G039082P08AtanReduced = N3.frac (932983100370150000000000) (46477486560856261481345849) := by simp only [q11EdgeS005G039082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (46477486560856261481345849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46477486560856261481345849 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((932983100370150000000000 : Int) * 1 - (0 : Int) * 46477486560856261481345849) * (46477486560856261481345849 : Int) = (932983100370150000000000 : Int) * 46477486560856261481345849 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P08AtanReduced - ((q11EdgeS005G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (932983100370150000000000) (46477486560856261481345849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (46477486560856261481345849 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (932983100370150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 46477486560856261481345849 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P08AtanReduced * ((q11EdgeS005G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082P08AtanReduced * ((q11EdgeS005G039082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46477486560856261481345849 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46477486560856261481345849 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (932983100370150000000000 : Int) * 1 * (46477486560856261481345849 : Int) = (932983100370150000000000 : Int) * 46477486560856261481345849 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082P08AtanReduced - ((q11EdgeS005G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P08AtanReduced * ((q11EdgeS005G039082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (932983100370150000000000) (46477486560856261481345849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082P08AtanRatio = N3.frac (932983100370150000000000) (46477486560856261481345849) := by simp only [q11EdgeS005G039082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (46477486560856261481345849 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (46477486560856261481345849 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (932983100370150000000000 : Int) * 46477486560856261481345849 = (932983100370150000000000 : Int) * 46477486560856261481345849 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082P08AtanReduced - ((q11EdgeS005G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P08AtanReduced * ((q11EdgeS005G039082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082P08AtanDown_exact : rdn q11EdgeS005G039082P08AtanRatio = q11EdgeS005G039082P08AtanDown := by
  have hBridge1 : q11EdgeS005G039082P08AtanRatio = N3.frac (932983100370150000000000) (46477486560856261481345849) := by simp only [q11EdgeS005G039082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (46477486560856261481345849 : Nat) := by decide +kernel
  have hInt3 : (22071455306 : Int) * 46477486560856261481345849 ≤ (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 < ((22071455306 : Int)+1) * 46477486560856261481345849 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082P08AtanRatio) = N3.frac (22071455306) 1099511627776 := root129_rdn_cert (22071455306 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22071455306 : Int) * 549755813888 = (11035727653 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082P08AtanRatio) = q11EdgeS005G039082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082P08AtanUp_exact : rup q11EdgeS005G039082P08AtanRatio = q11EdgeS005G039082P08AtanUp := by
  have hBridge1 : q11EdgeS005G039082P08AtanRatio = N3.frac (932983100370150000000000) (46477486560856261481345849) := by simp only [q11EdgeS005G039082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (46477486560856261481345849 : Nat) := by decide +kernel
  have hInt3 : ((22071455307 : Int)-1) * 46477486560856261481345849 < (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 ≤ (22071455307 : Int) * 46477486560856261481345849 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082P08AtanRatio) = N3.frac (22071455307) 1099511627776 := root129_rup_cert (22071455307 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P08AtanUp = N3.frac (22071455307) (1099511627776) := by simp only [q11EdgeS005G039082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22071455307 : Int) * 1099511627776 = (22071455307 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082P08AtanRatio) = q11EdgeS005G039082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082P08AtanH0 : Rat := ((8736615517047619892596151988693580803478248775315100068029431127535628490105573293219124168210992055212891323335086422237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G039082P08AtanH1 : Rat := ((9634643439553253754378909891821562479855173923650531412425369054348816143172648227500733143024347 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G039082P08AtanH2 : Rat := ((19126135961307337615936980524095961407413159602928411488169031889929470637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G039082P08AtanH3 : Rat := ((9040208103392141021783500723013347893075447396175 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G039082P08AtanH4 : Rat := ((3323449918376749530446303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G039082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P08AtanP1 : Rat := ((121787284831188888409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G039082P08AtanP2 : Rat := ((14832142746553131111497350526589054551281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G039082P08AtanP3 : Rat := ((1806366393331318441996272758653168161672538761629516677001929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G039082P08AtanP4 : Rat := ((219992458454128659722270643648840545591466173430329741864573583911996860258740961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G039082P08AtanP5 : Rat := ((26792284198466455054985851194147286752595567671812676616188101149535020856037554857700931499466421049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G039082P08AtanP6 : Rat := ((3262959546956795447116145794991803376853762659701550530530174070803523382274637880666889770120858295163489004339869721041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G039082P08AtanH6_exact : hsum (-q11EdgeS005G039082P08AtanDown ^ 2) 6 0 = q11EdgeS005G039082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge8 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (-121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082P08AtanH5_exact : hsum (-q11EdgeS005G039082P08AtanDown ^ 2) 5 1 = q11EdgeS005G039082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge8 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (-121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-121787284831188888409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH6)) = q11EdgeS005G039082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P08AtanDown ^ 2) 5 0 q11EdgeS005G039082P08AtanH6 q11EdgeS005G039082P08AtanH5 q11EdgeS005G039082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a4a7426be7f27ce0 : q11EdgeS005G039082P08AtanH4 = N3.frac (3323449918376749530446303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanH4_exact : hsum (-q11EdgeS005G039082P08AtanDown ^ 2) 4 2 = q11EdgeS005G039082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge8 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (-121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P08AtanH4 = N3.frac (3323449918376749530446303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4a7426be7f27ce0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-121787284831188888409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-121787284831188888409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH5) = N3.frac (-121787284831188888409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-121787284831188888409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323449918376749530446303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH5)) = N3.frac (3323449918376749530446303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323449918376749530446303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323449918376749530446303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH5)) = q11EdgeS005G039082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P08AtanDown ^ 2) 4 1 q11EdgeS005G039082P08AtanH5 q11EdgeS005G039082P08AtanH4 q11EdgeS005G039082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_53c66776bc408547 : q11EdgeS005G039082P08AtanH3 = N3.frac (9040208103392141021783500723013347893075447396175) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanH3_exact : hsum (-q11EdgeS005G039082P08AtanDown ^ 2) 3 3 = q11EdgeS005G039082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge8 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (-121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P08AtanH3 = N3.frac (9040208103392141021783500723013347893075447396175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53c66776bc408547
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P08AtanH4 = N3.frac (3323449918376749530446303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4a7426be7f27ce0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-121787284831188888409 : Int) * (3323449918376749530446303 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-404753941831540657399882774093327292233601927 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH4) = N3.frac (-404753941831540657399882774093327292233601927) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-404753941831540657399882774093327292233601927 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040208103392141021783500723013347893075447396175 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH4)) = N3.frac (9040208103392141021783500723013347893075447396175) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040208103392141021783500723013347893075447396175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040208103392141021783500723013347893075447396175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH4)) = q11EdgeS005G039082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P08AtanDown ^ 2) 3 2 q11EdgeS005G039082P08AtanH4 q11EdgeS005G039082P08AtanH3 q11EdgeS005G039082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a0b6e6c5732aab76 : q11EdgeS005G039082P08AtanH2 = N3.frac (19126135961307337615936980524095961407413159602928411488169031889929470637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanH2_exact : hsum (-q11EdgeS005G039082P08AtanDown ^ 2) 2 4 = q11EdgeS005G039082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge8 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (-121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P08AtanH2 = N3.frac (19126135961307337615936980524095961407413159602928411488169031889929470637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0b6e6c5732aab76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P08AtanH3 = N3.frac (9040208103392141021783500723013347893075447396175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53c66776bc408547
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-121787284831188888409 : Int) * (9040208103392141021783500723013347893075447396175 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1100982399221040566432545227190629356262893585580008548297051688435575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH3) = N3.frac (-1100982399221040566432545227190629356262893585580008548297051688435575) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1100982399221040566432545227190629356262893585580008548297051688435575 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126135961307337615936980524095961407413159602928411488169031889929470637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH3)) = N3.frac (19126135961307337615936980524095961407413159602928411488169031889929470637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126135961307337615936980524095961407413159602928411488169031889929470637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126135961307337615936980524095961407413159602928411488169031889929470637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH3)) = q11EdgeS005G039082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P08AtanDown ^ 2) 2 3 q11EdgeS005G039082P08AtanH3 q11EdgeS005G039082P08AtanH2 q11EdgeS005G039082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1a047a16b63160d7 : q11EdgeS005G039082P08AtanH1 = N3.frac (9634643439553253754378909891821562479855173923650531412425369054348816143172648227500733143024347) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanH1_exact : hsum (-q11EdgeS005G039082P08AtanDown ^ 2) 1 5 = q11EdgeS005G039082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge8 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (-121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P08AtanH1 = N3.frac (9634643439553253754378909891821562479855173923650531412425369054348816143172648227500733143024347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a047a16b63160d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P08AtanH2 = N3.frac (19126135961307337615936980524095961407413159602928411488169031889929470637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0b6e6c5732aab76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-121787284831188888409 : Int) * (19126135961307337615936980524095961407413159602928411488169031889929470637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2329320168039781426754446560596474699996870575773076984135074692839260251726129048177835146533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH2) = N3.frac (-2329320168039781426754446560596474699996870575773076984135074692839260251726129048177835146533) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2329320168039781426754446560596474699996870575773076984135074692839260251726129048177835146533 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634643439553253754378909891821562479855173923650531412425369054348816143172648227500733143024347 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH2)) = N3.frac (9634643439553253754378909891821562479855173923650531412425369054348816143172648227500733143024347) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634643439553253754378909891821562479855173923650531412425369054348816143172648227500733143024347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634643439553253754378909891821562479855173923650531412425369054348816143172648227500733143024347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH2)) = q11EdgeS005G039082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P08AtanDown ^ 2) 1 4 q11EdgeS005G039082P08AtanH2 q11EdgeS005G039082P08AtanH1 q11EdgeS005G039082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b39e3e1db0679aed : q11EdgeS005G039082P08AtanH0 = N3.frac (8736615517047619892596151988693580803478248775315100068029431127535628490105573293219124168210992055212891323335086422237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanH0_exact : hsum (-q11EdgeS005G039082P08AtanDown ^ 2) 0 6 = q11EdgeS005G039082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge8 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (-121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P08AtanH0 = N3.frac (8736615517047619892596151988693580803478248775315100068029431127535628490105573293219124168210992055212891323335086422237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b39e3e1db0679aed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P08AtanH1 = N3.frac (9634643439553253754378909891821562479855173923650531412425369054348816143172648227500733143024347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a047a16b63160d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-121787284831188888409 : Int) * (9634643439553253754378909891821562479855173923650531412425369054348816143172648227500733143024347 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1173377064819817518847943914266993936234205303317385054782417789902769941648131968103516472286837292386499795353093923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH1) = N3.frac (-1173377064819817518847943914266993936234205303317385054782417789902769941648131968103516472286837292386499795353093923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1173377064819817518847943914266993936234205303317385054782417789902769941648131968103516472286837292386499795353093923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736615517047619892596151988693580803478248775315100068029431127535628490105573293219124168210992055212891323335086422237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH1)) = N3.frac (8736615517047619892596151988693580803478248775315100068029431127535628490105573293219124168210992055212891323335086422237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736615517047619892596151988693580803478248775315100068029431127535628490105573293219124168210992055212891323335086422237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736615517047619892596151988693580803478248775315100068029431127535628490105573293219124168210992055212891323335086422237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P08AtanDown ^ 2)) * q11EdgeS005G039082P08AtanH1)) = q11EdgeS005G039082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P08AtanDown ^ 2) 0 5 q11EdgeS005G039082P08AtanH1 q11EdgeS005G039082P08AtanH0 q11EdgeS005G039082P08AtanH1_exact hBridge33
theorem q11EdgeS005G039082P08AtanP0_exact : (q11EdgeS005G039082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G039082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_344b16f71bb140d2 : q11EdgeS005G039082P08AtanP1 = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanP1_exact : (q11EdgeS005G039082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G039082P08AtanP1 = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_344b16f71bb140d2
  have hBridge2 : q11EdgeS005G039082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge10 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (121787284831188888409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P08AtanP0 * (q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121787284831188888409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (121787284831188888409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P08AtanP0 * (q11EdgeS005G039082P08AtanDown ^ 2)) = q11EdgeS005G039082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08AtanDown ^ 2) 0 q11EdgeS005G039082P08AtanP0 q11EdgeS005G039082P08AtanP1 q11EdgeS005G039082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0ffe8cf4abe331fe : q11EdgeS005G039082P08AtanP2 = N3.frac (14832142746553131111497350526589054551281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanP2_exact : (q11EdgeS005G039082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G039082P08AtanP2 = N3.frac (14832142746553131111497350526589054551281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ffe8cf4abe331fe
  have hBridge2 : q11EdgeS005G039082P08AtanP1 = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_344b16f71bb140d2
  have hBridge3 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge10 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121787284831188888409 : Int) * (121787284831188888409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14832142746553131111497350526589054551281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P08AtanP1 * (q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (14832142746553131111497350526589054551281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14832142746553131111497350526589054551281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14832142746553131111497350526589054551281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P08AtanP1 * (q11EdgeS005G039082P08AtanDown ^ 2)) = q11EdgeS005G039082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08AtanDown ^ 2) 1 q11EdgeS005G039082P08AtanP1 q11EdgeS005G039082P08AtanP2 q11EdgeS005G039082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1afebbad8c39459d : q11EdgeS005G039082P08AtanP3 = N3.frac (1806366393331318441996272758653168161672538761629516677001929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanP3_exact : (q11EdgeS005G039082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G039082P08AtanP3 = N3.frac (1806366393331318441996272758653168161672538761629516677001929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1afebbad8c39459d
  have hBridge2 : q11EdgeS005G039082P08AtanP2 = N3.frac (14832142746553131111497350526589054551281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ffe8cf4abe331fe
  have hBridge3 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge10 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14832142746553131111497350526589054551281 : Int) * (121787284831188888409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1806366393331318441996272758653168161672538761629516677001929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P08AtanP2 * (q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (1806366393331318441996272758653168161672538761629516677001929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1806366393331318441996272758653168161672538761629516677001929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1806366393331318441996272758653168161672538761629516677001929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P08AtanP2 * (q11EdgeS005G039082P08AtanDown ^ 2)) = q11EdgeS005G039082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08AtanDown ^ 2) 2 q11EdgeS005G039082P08AtanP2 q11EdgeS005G039082P08AtanP3 q11EdgeS005G039082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c799b9398522aa7 : q11EdgeS005G039082P08AtanP4 = N3.frac (219992458454128659722270643648840545591466173430329741864573583911996860258740961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanP4_exact : (q11EdgeS005G039082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G039082P08AtanP4 = N3.frac (219992458454128659722270643648840545591466173430329741864573583911996860258740961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7c799b9398522aa7
  have hBridge2 : q11EdgeS005G039082P08AtanP3 = N3.frac (1806366393331318441996272758653168161672538761629516677001929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1afebbad8c39459d
  have hBridge3 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge10 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1806366393331318441996272758653168161672538761629516677001929 : Int) * (121787284831188888409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (219992458454128659722270643648840545591466173430329741864573583911996860258740961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P08AtanP3 * (q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (219992458454128659722270643648840545591466173430329741864573583911996860258740961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219992458454128659722270643648840545591466173430329741864573583911996860258740961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (219992458454128659722270643648840545591466173430329741864573583911996860258740961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P08AtanP3 * (q11EdgeS005G039082P08AtanDown ^ 2)) = q11EdgeS005G039082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08AtanDown ^ 2) 3 q11EdgeS005G039082P08AtanP3 q11EdgeS005G039082P08AtanP4 q11EdgeS005G039082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_843810f2dcc5b952 : q11EdgeS005G039082P08AtanP5 = N3.frac (26792284198466455054985851194147286752595567671812676616188101149535020856037554857700931499466421049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanP5_exact : (q11EdgeS005G039082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G039082P08AtanP5 = N3.frac (26792284198466455054985851194147286752595567671812676616188101149535020856037554857700931499466421049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_843810f2dcc5b952
  have hBridge2 : q11EdgeS005G039082P08AtanP4 = N3.frac (219992458454128659722270643648840545591466173430329741864573583911996860258740961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7c799b9398522aa7
  have hBridge3 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge10 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219992458454128659722270643648840545591466173430329741864573583911996860258740961 : Int) * (121787284831188888409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (26792284198466455054985851194147286752595567671812676616188101149535020856037554857700931499466421049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P08AtanP4 * (q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (26792284198466455054985851194147286752595567671812676616188101149535020856037554857700931499466421049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26792284198466455054985851194147286752595567671812676616188101149535020856037554857700931499466421049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (26792284198466455054985851194147286752595567671812676616188101149535020856037554857700931499466421049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P08AtanP4 * (q11EdgeS005G039082P08AtanDown ^ 2)) = q11EdgeS005G039082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08AtanDown ^ 2) 4 q11EdgeS005G039082P08AtanP4 q11EdgeS005G039082P08AtanP5 q11EdgeS005G039082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_099a95a6581457ef : q11EdgeS005G039082P08AtanP6 = N3.frac (3262959546956795447116145794991803376853762659701550530530174070803523382274637880666889770120858295163489004339869721041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanP6_exact : (q11EdgeS005G039082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G039082P08AtanP6 = N3.frac (3262959546956795447116145794991803376853762659701550530530174070803523382274637880666889770120858295163489004339869721041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_099a95a6581457ef
  have hBridge2 : q11EdgeS005G039082P08AtanP5 = N3.frac (26792284198466455054985851194147286752595567671812676616188101149535020856037554857700931499466421049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_843810f2dcc5b952
  have hBridge3 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11035727653 : Int) * (11035727653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (121787284831188888409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P08AtanDown ^ 2) = (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanDown) := pow_two q11EdgeS005G039082P08AtanDown
  have hBridge10 : (q11EdgeS005G039082P08AtanDown ^ 2) = N3.frac (121787284831188888409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26792284198466455054985851194147286752595567671812676616188101149535020856037554857700931499466421049 : Int) * (121787284831188888409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3262959546956795447116145794991803376853762659701550530530174070803523382274637880666889770120858295163489004339869721041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P08AtanP5 * (q11EdgeS005G039082P08AtanDown ^ 2)) = N3.frac (3262959546956795447116145794991803376853762659701550530530174070803523382274637880666889770120858295163489004339869721041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3262959546956795447116145794991803376853762659701550530530174070803523382274637880666889770120858295163489004339869721041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3262959546956795447116145794991803376853762659701550530530174070803523382274637880666889770120858295163489004339869721041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P08AtanP5 * (q11EdgeS005G039082P08AtanDown ^ 2)) = q11EdgeS005G039082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P08AtanDown ^ 2) 5 q11EdgeS005G039082P08AtanP5 q11EdgeS005G039082P08AtanP6 q11EdgeS005G039082P08AtanP5_exact hBridge19
def q11EdgeS005G039082P08AtanSeries : QI := ⟨((378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347 : Rat) / (45045 * 2 ^ 507)), ((378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G039082P08AtanShifted : QI := ⟨((378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347 : Rat) / (45045 * 2 ^ 507)), ((378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G039082P08AtanPositive : QI := ⟨((558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471 : Rat) / (859165191650390625 * 2 ^ 507)), ((558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G039082P08AtanValue : QI := ⟨((-1705040334797 : Rat) / 1099511627776), ((-1705040334795 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aae085a6fa2a1326 : q11EdgeS005G039082P08AtanSeries.lo = N3.frac (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaba634aac40b766 : q11EdgeS005G039082P08AtanSeries.hi = N3.frac (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanSeries_exact : atser q11EdgeS005G039082P08AtanRatio = q11EdgeS005G039082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082P08AtanRatio q11EdgeS005G039082P08AtanDown q11EdgeS005G039082P08AtanUp q11EdgeS005G039082P08AtanH0 q11EdgeS005G039082P08AtanP6 q11EdgeS005G039082P08AtanSeries
    q11EdgeS005G039082P08AtanDown_exact q11EdgeS005G039082P08AtanUp_exact q11EdgeS005G039082P08AtanH0_exact q11EdgeS005G039082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P08AtanDown = N3.frac (11035727653) (549755813888) := by simp only [q11EdgeS005G039082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P08AtanUp = N3.frac (22071455307) (1099511627776) := by simp only [q11EdgeS005G039082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P08AtanH0 = N3.frac (8736615517047619892596151988693580803478248775315100068029431127535628490105573293219124168210992055212891323335086422237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b39e3e1db0679aed
  have hBridge7 : q11EdgeS005G039082P08AtanP6 = N3.frac (3262959546956795447116145794991803376853762659701550530530174070803523382274637880666889770120858295163489004339869721041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_099a95a6581457ef
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (11035727653 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11035727653 : Int) * (8736615517047619892596151988693580803478248775315100068029431127535628490105573293219124168210992055212891323335086422237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (96414909455111311766556244463016693016534868593758233609214574312003905070992712081396565971566668562276207579012777415025695019761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanH0) = N3.frac (96414909455111311766556244463016693016534868593758233609214574312003905070992712081396565971566668562276207579012777415025695019761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11035727653 : Int) * (3262959546956795447116145794991803376853762659701550530530174070803523382274637880666889770120858295163489004339869721041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (36009132902971459512004149252570713434283848720767229916748662744070022919600311300236909517625569040030151761154937290909559646773 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanP6) = N3.frac (36009132902971459512004149252570713434283848720767229916748662744070022919600311300236909517625569040030151761154937290909559646773) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (36009132902971459512004149252570713434283848720767229916748662744070022919600311300236909517625569040030151761154937290909559646773 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (36009132902971459512004149252570713434283848720767229916748662744070022919600311300236909517625569040030151761154937290909559646773 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanP6) / (13 : Rat)) = N3.frac (36009132902971459512004149252570713434283848720767229916748662744070022919600311300236909517625569040030151761154937290909559646773) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((96414909455111311766556244463016693016534868593758233609214574312003905070992712081396565971566668562276207579012777415025695019761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (36009132902971459512004149252570713434283848720767229916748662744070022919600311300236909517625569040030151761154937290909559646773 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanH0) - ((q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanP6) / (13 : Rat))) = N3.frac (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((96414909455111311766556244463016693016534868593758233609214574312003905070992712081396565971566668562276207579012777415025695019761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (36009132902971459512004149252570713434283848720767229916748662744070022919600311300236909517625569040030151761154937290909559646773 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (378815038667294783259395581615962777193131932904010378006872472065401749146343107789232279593119963027178798991089801806497948978151045186270359143664486237 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanH0) + ((q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanP6) / (13 : Rat))) = N3.frac (378815038667294783259395581615962777193131932904010378006872472065401749146343107789232279593119963027178798991089801806497948978151045186270359143664486237) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((22071455307 : Int) * 549755813888 - (11035727653 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P08AtanUp - q11EdgeS005G039082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((378815038667294783259395581615962777193131932904010378006872472065401749146343107789232279593119963027178798991089801806497948978151045186270359143664486237 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanH0) + ((q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P08AtanUp - q11EdgeS005G039082P08AtanDown)) = N3.frac (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082P08AtanSeries.lo = N3.frac (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aae085a6fa2a1326
  have hBridge52 : q11EdgeS005G039082P08AtanSeries.hi = N3.frac (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eaba634aac40b766
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanH0) - ((q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanP6) / (13 : Rat))) = q11EdgeS005G039082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanH0) + ((q11EdgeS005G039082P08AtanDown * q11EdgeS005G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P08AtanUp - q11EdgeS005G039082P08AtanDown)) = q11EdgeS005G039082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c8dd635ef1a24d1e : q11EdgeS005G039082P08AtanShifted.lo = N3.frac (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76b221a4bc669eca : q11EdgeS005G039082P08AtanShifted.hi = N3.frac (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanShifted_exact : atanS q11EdgeS005G039082P08AtanReduced = q11EdgeS005G039082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082P08AtanReduced q11EdgeS005G039082P08AtanRatio q11EdgeS005G039082P08AtanIndex q11EdgeS005G039082P08AtanSeries q11EdgeS005G039082P08AtanShifted
    q11EdgeS005G039082P08AtanIndex_exact q11EdgeS005G039082P08AtanRatio_exact q11EdgeS005G039082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P08AtanSeries.lo = N3.frac (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aae085a6fa2a1326
  have hBridge5 : q11EdgeS005G039082P08AtanSeries.hi = N3.frac (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eaba634aac40b766
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082P08AtanSeries.lo) = N3.frac (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082P08AtanSeries.hi) = N3.frac (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082P08AtanShifted.lo = N3.frac (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8dd635ef1a24d1e
  have hBridge17 : q11EdgeS005G039082P08AtanShifted.hi = N3.frac (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76b221a4bc669eca
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082P08AtanSeries.lo) = q11EdgeS005G039082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082P08AtanSeries.hi) = q11EdgeS005G039082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_814ee87489eabd8d : q11EdgeS005G039082P08AtanPositive.lo = N3.frac (558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9174a727a536e618 : q11EdgeS005G039082P08AtanPositive.hi = N3.frac (558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P08AtanPositive_exact : atanP q11EdgeS005G039082P08AtanMagnitude = q11EdgeS005G039082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082P08AtanMagnitude q11EdgeS005G039082P08AtanReduced q11EdgeS005G039082P08AtanShifted q11EdgeS005G039082P08AtanPositive
    q11EdgeS005G039082P08AtanReduced_exact q11EdgeS005G039082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P08AtanMagnitude = N3.frac (46477486560856261481345849) (932983100370150000000000) := by simp only [q11EdgeS005G039082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 932983100370150000000000 < (46477486560856261481345849 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082P08AtanShifted.lo = N3.frac (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8dd635ef1a24d1e
  have hBridge24 : q11EdgeS005G039082P08AtanShifted.hi = N3.frac (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76b221a4bc669eca
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (378815038684460208485101620441961806394307857738293288570390981036404034943013624143619040134906973331438442038073981995995478437175148465625039418520667997 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P08AtanShifted.hi) = N3.frac (558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (378815038667294783259146038324945184978713744149690062962772884993766832243020039556415874334287132869868157208132656613050540026446241470844355895312349347 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P08AtanShifted.lo) = N3.frac (558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082P08AtanPositive.lo = N3.frac (558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_814ee87489eabd8d
  have hBridge46 : q11EdgeS005G039082P08AtanPositive.hi = N3.frac (558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9174a727a536e618
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P08AtanShifted.hi) = q11EdgeS005G039082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P08AtanShifted.lo) = q11EdgeS005G039082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082P08AtanValue_exact : atanI q11EdgeS005G039082P08AtanArgument = q11EdgeS005G039082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082P08AtanArgument q11EdgeS005G039082P08AtanMagnitude q11EdgeS005G039082P08AtanPositive q11EdgeS005G039082P08AtanValue
    q11EdgeS005G039082P08AtanMagnitude_exact q11EdgeS005G039082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P08AtanArgument = N3.frac (-46477486560856261481345849) (932983100370150000000000) := by simp only [q11EdgeS005G039082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-46477486560856261481345849 : Int) * 1 < (0 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G039082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P08AtanPositive.lo = N3.frac (558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_814ee87489eabd8d
  have hBridge10 : q11EdgeS005G039082P08AtanPositive.hi = N3.frac (558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9174a727a536e618
  have hBridge11 : (-q11EdgeS005G039082P08AtanPositive.hi) = N3.frac (-558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-1705040334797 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (-558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179357737506703381266111364514847283156133843324868305474827404517302239339449619666768645685988180501268047249811922426993930913807270677785403595602112789809759128649728 rfl
  have hInt14 : (-558237884021036935562145647592538473789848260895063007766208870379717815996483878821853057111956782509630145967612539863542830234554051292903118032127853393095331091181097 : Int) * 1099511627776 < ((-1705040334797 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180627320922695326094103796358197648024526901216171375780726452113289427796899416770528476649999008851421627277839306573519231491244993799966509307873087210190240871350271 rfl
  have hBridge15 : (rdn (-q11EdgeS005G039082P08AtanPositive.hi)) = N3.frac (-1705040334797) 1099511627776 := root129_rdn_cert (-1705040334797 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G039082P08AtanPositive.lo) = N3.frac (-558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1705040334795 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (-558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179357739490975471228285833504064834546714104498674641547073726917191112967005392135829987940939924552398887562392927224277489729743829997129521238414254257798736724885503 rfl
  have hInt19 : (-558237884020709531056982006515994037980563471681491331205863388006297033737438287567050868471545197230749280838759955956441839549089087174519878172189835748799528069632471 : Int) * 1099511627776 ≤ (-1705040334795 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180627318938423236131929327368980096633946640042365039708480129713400554169343644301467134395047264800290786965258301776235672675308434480622391665060945742201263275114496 rfl
  have hBridge20 : (rup (-q11EdgeS005G039082P08AtanPositive.lo)) = N3.frac (-1705040334795) 1099511627776 := root129_rup_cert (-1705040334795 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P08AtanValue.lo = N3.frac (-1705040334797) (1099511627776) := by simp only [q11EdgeS005G039082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G039082P08AtanValue.hi = N3.frac (-1705040334795) (1099511627776) := by simp only [q11EdgeS005G039082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1705040334797 : Int) * 1099511627776 = (-1705040334797 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G039082P08AtanPositive.hi)) = q11EdgeS005G039082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1705040334795 : Int) * 1099511627776 = (-1705040334795 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G039082P08AtanPositive.lo)) = q11EdgeS005G039082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G039082P08 : EV := ⟨⟨((973226344447 : Rat) / 1099511627776), ((973226344449 : Rat) / 1099511627776)⟩, ⟨((370031319491 : Rat) / 1099511627776), ((92507829873 : Rat) / 274877906944)⟩, ⟨((-1705040334797 : Rat) / 1099511627776), ((-1705040334795 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G039082P08AtU_exact : edge q11EdgeS005G039082P08U q11EdgeS005G039082Y = q11EdgeS005G039082P08 := by
  refine q11Edge082_exact q11EdgeS005G039082P08U q11EdgeS005G039082Y q11EdgeS005G039082P08LogArgument q11EdgeS005G039082P08AtanArgument q11EdgeS005G039082P08LogValue q11EdgeS005G039082P08AtanValue q11EdgeS005G039082P08
    q11EdgeS005G039082P08LogArgument_exact q11EdgeS005G039082P08AtanArgument_exact q11EdgeS005G039082P08LogValue_exact q11EdgeS005G039082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P08U = N3.frac (-46477486560856261481345849) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-46477486560856261481345849 : Int) * 1 < (0 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G039082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082P08LogValue.lo = N3.frac (370031319491) (549755813888) := by simp only [q11EdgeS005G039082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082P08LogValue.hi = N3.frac (92507829873) (137438953472) := by simp only [q11EdgeS005G039082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (370031319491 : Int) * (1099511627776 : Int) = (370031319491 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.lo) = N3.frac (370031319491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (92507829873 : Int) * (274877906944 : Int) = (92507829873 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.hi) = N3.frac (92507829873) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082P08AtanValue.lo = N3.frac (-1705040334797) (1099511627776) := by simp only [q11EdgeS005G039082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082P08AtanValue.hi = N3.frac (-1705040334795) (1099511627776) := by simp only [q11EdgeS005G039082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((92507829873 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-182370077071 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.hi) - (1 : Rat)) = N3.frac (-182370077071) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (702050695513307065387863045570560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-46477486560856261481345849 : Int) * (-182370077071 : Int) * (702050695513307065387863045570560000 : Int) = (652007908166901779854305470071994483 : Int) * 33202592173158307014245000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.hi) - (1 : Rat))) = N3.frac (652007908166901779854305470071994483) (702050695513307065387863045570560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (-1705040334797 : Int) * (57041619010456199062763872452608 : Int) = (-2485584090336036891601733671875 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082P08AtanValue.lo) = N3.frac (-2485584090336036891601733671875) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (702050695513307065387863045570560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((652007908166901779854305470071994483 : Int) * 57041619010456199062763872452608 + (-2485584090336036891601733671875 : Int) * 702050695513307065387863045570560000) * (9126659041672991850042219592417280000 : Int) = (8078409351715957235449693723435928279 : Int) * 702050695513307065387863045570560000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P08AtanValue.lo)) = N3.frac (8078409351715957235449693723435928279) (9126659041672991850042219592417280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((370031319491 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-729480308285 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.lo) - (1 : Rat)) = N3.frac (-729480308285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7301327233338393480033775673933824000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-46477486560856261481345849 : Int) * (-729480308285 : Int) * (7301327233338393480033775673933824000 : Int) = (6780882244945074007796948141045011793 : Int) * 33202592173158307014245000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.lo) - (1 : Rat))) = N3.frac (6780882244945074007796948141045011793) (7301327233338393480033775673933824000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (-1705040334795 : Int) * (57041619010456199062763872452608 : Int) = (-2485584090333121319413076953125 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082P08AtanValue.hi) = N3.frac (-2485584090333121319413076953125) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7301327233338393480033775673933824000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (7301327233338393480033775673933824000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((6780882244945074007796948141045011793 : Int) * 57041619010456199062763872452608 + (-2485584090333121319413076953125 : Int) * 7301327233338393480033775673933824000) * (7301327233338393480033775673933824000 : Int) = (6462727481382434478912074291045011793 : Int) * 7301327233338393480033775673933824000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P08AtanValue.hi)) = N3.frac (6462727481382434478912074291045011793) (7301327233338393480033775673933824000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9126659041672991850042219592417280000 : Nat) := by decide +kernel
  have hInt79 : (973226344447 : Int) * 9126659041672991850042219592417280000 ≤ (8078409351715957235449693723435928279 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8078409351715957235449693723435928279 : Int) * 1099511627776 < ((973226344447 : Int)+1) * 9126659041672991850042219592417280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P08AtanValue.lo))) = N3.frac (973226344447) 1099511627776 := root129_rdn_cert (973226344447 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7301327233338393480033775673933824000 : Nat) := by decide +kernel
  have hInt83 : ((973226344449 : Int)-1) * 7301327233338393480033775673933824000 < (6462727481382434478912074291045011793 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (6462727481382434478912074291045011793 : Int) * 1099511627776 ≤ (973226344449 : Int) * 7301327233338393480033775673933824000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P08AtanValue.hi))) = N3.frac (973226344449) 1099511627776 := root129_rup_cert (973226344449 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082P08.g.lo = N3.frac (973226344447) (1099511627776) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (973226344447 : Int) * 1099511627776 = (973226344447 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P08AtanValue.lo))) = q11EdgeS005G039082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082P08.g.hi = N3.frac (973226344449) (1099511627776) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (973226344449 : Int) * 1099511627776 = (973226344449 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P08AtanValue.hi))) = q11EdgeS005G039082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082P08.l.lo = N3.frac (370031319491) (1099511627776) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (370031319491 : Int) * 1099511627776 = (370031319491 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.lo) = q11EdgeS005G039082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082P08.l.hi = N3.frac (92507829873) (274877906944) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (92507829873 : Int) * 274877906944 = (92507829873 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P08LogValue.hi) = q11EdgeS005G039082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082P08.a.lo = N3.frac (-1705040334797) (1099511627776) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1705040334797 : Int) * 1099511627776 = (-1705040334797 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082P08AtanValue.lo = q11EdgeS005G039082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082P08.a.hi = N3.frac (-1705040334795) (1099511627776) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1705040334795 : Int) * 1099511627776 = (-1705040334795 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082P08AtanValue.hi = q11EdgeS005G039082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082P08_exact : edge (q11EdgeS005G039082X - pinnedEdge 8) q11EdgeS005G039082Y = q11EdgeS005G039082P08 := by
  rw [q11EdgeS005G039082P08U_exact]
  exact q11EdgeS005G039082P08AtU_exact

end Li2Lean.P0.Q11Data
end
