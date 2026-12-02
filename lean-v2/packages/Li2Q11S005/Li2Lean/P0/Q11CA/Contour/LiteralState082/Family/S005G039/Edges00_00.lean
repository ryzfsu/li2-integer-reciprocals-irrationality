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

def q11EdgeS005G039082P00U : Rat := ((-13274894387697954467100849 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082P00LogArgument : Rat := ((177093278470110946833951424566715156109095136520801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082P00AtanArgument : Rat := ((-4424964795899318155700283 : Rat) / 310994366790050000000000)
theorem q11EdgeS005G039082P00U_exact : q11EdgeS005G039082X - pinnedEdge 0 = q11EdgeS005G039082P00U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 32 - (8 : Int) * 33202592173158307014245000) * (33202592173158307014245000 : Int) = (-13274894387697954467100849 : Int) * 33202592173158307014245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X - pinnedEdge 0) = N3.frac (-13274894387697954467100849) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082P00U = N3.frac (-13274894387697954467100849) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-13274894387697954467100849 : Int) * 33202592173158307014245000 = (-13274894387697954467100849 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X - pinnedEdge 0) = q11EdgeS005G039082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082P00LogArgument_exact : q11EdgeS005G039082P00U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082P00LogArgument := by
  have hBridge1 : q11EdgeS005G039082P00U = N3.frac (-13274894387697954467100849) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-13274894387697954467100849 : Int) * (-13274894387697954467100849 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (176222821004534649444884413544215156109095136520801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P00U * q11EdgeS005G039082P00U) = N3.frac (176222821004534649444884413544215156109095136520801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00U ^ 2) = (q11EdgeS005G039082P00U * q11EdgeS005G039082P00U) := pow_two q11EdgeS005G039082P00U
  have hBridge8 : (q11EdgeS005G039082P00U ^ 2) = N3.frac (176222821004534649444884413544215156109095136520801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((176222821004534649444884413544215156109095136520801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (177093278470110946833951424566715156109095136520801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082P00U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (177093278470110946833951424566715156109095136520801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082P00LogArgument = N3.frac (177093278470110946833951424566715156109095136520801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (177093278470110946833951424566715156109095136520801 : Int) * 1102412127017073268393229134119529166632920025000000 = (177093278470110946833951424566715156109095136520801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082P00U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082P00AtanArgument_exact : q11EdgeS005G039082P00U / q11EdgeS005G039082Y = q11EdgeS005G039082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G039082P00U = N3.frac (-13274894387697954467100849) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-13274894387697954467100849 : Int) * 6640518434631661402849 * (310994366790050000000000 : Int) = (-4424964795899318155700283 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P00U / q11EdgeS005G039082Y) = N3.frac (-4424964795899318155700283) (310994366790050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082P00AtanArgument = N3.frac (-4424964795899318155700283) (310994366790050000000000) := by simp only [q11EdgeS005G039082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4424964795899318155700283 : Int) * 310994366790050000000000 = (-4424964795899318155700283 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P00U / q11EdgeS005G039082Y) = q11EdgeS005G039082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082P00LogK : Int := -3
def q11EdgeS005G039082P00LogDown : Rat := ((1413018700407 : Rat) / 1099511627776)
def q11EdgeS005G039082P00LogUp : Rat := ((176627337551 : Rat) / 137438953472)
def q11EdgeS005G039082P00LogY : Rat := ((313507072631 : Rat) / 2512530328183)
theorem q11EdgeS005G039082P00LogK_exact : logRed q11EdgeS005G039082P00LogArgument = q11EdgeS005G039082P00LogK := by
  have hBridge1 : q11EdgeS005G039082P00LogArgument = N3.frac (177093278470110946833951424566715156109095136520801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-540747624581145683897452405072780795598191365880799 : Int) * 177093278470110946833951424566715156109095136520801 + (86866578582654459076411244996667898728945457305430 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082P00LogArgument.num = (177093278470110946833951424566715156109095136520801 : Int) ∧ q11EdgeS005G039082P00LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (-540747624581145683897452405072780795598191365880799) (86866578582654459076411244996667898728945457305430) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 166 ≤ 177093278470110946833951424566715156109095136520801 := by decide +kernel
  have hInt6 : (177093278470110946833951424566715156109095136520801 : Nat) < 2 ^ (166 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 177093278470110946833951424566715156109095136520801 = 166 := N3.log2 hInt5 hInt6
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
  have hInt22 : (177093278470110946833951424566715156109095136520801 : Int) * 8 * (137801515877134158549153641764941145829115003125000 : Int) = (177093278470110946833951424566715156109095136520801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082P00LogArgument / pow2z (-3 : Int)) = N3.frac (177093278470110946833951424566715156109095136520801) (137801515877134158549153641764941145829115003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (177093278470110946833951424566715156109095136520801 : Int) * 3 ≤ (4 : Int) * 137801515877134158549153641764941145829115003125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P00LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (137801515877134158549153641764941145829115003125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 137801515877134158549153641764941145829115003125000 ≤ (177093278470110946833951424566715156109095136520801 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082P00LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (166 : Int) - 169 = -3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082P00LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 177093278470110946833951424566715156109095136520801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G039082P00LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS005G039082P00LogDown_exact : rdn (q11EdgeS005G039082P00LogArgument / pow2z q11EdgeS005G039082P00LogK) = q11EdgeS005G039082P00LogDown := by
  have hInt1 : (-3 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G039082P00LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G039082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G039082P00LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G039082P00LogArgument = N3.frac (177093278470110946833951424566715156109095136520801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (137801515877134158549153641764941145829115003125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (177093278470110946833951424566715156109095136520801 : Int) * 8 * (137801515877134158549153641764941145829115003125000 : Int) = (177093278470110946833951424566715156109095136520801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P00LogArgument / pow2z q11EdgeS005G039082P00LogK) = N3.frac (177093278470110946833951424566715156109095136520801) (137801515877134158549153641764941145829115003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (137801515877134158549153641764941145829115003125000 : Nat) := by decide +kernel
  have hInt18 : (1413018700407 : Int) * 137801515877134158549153641764941145829115003125000 ≤ (177093278470110946833951424566715156109095136520801 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (177093278470110946833951424566715156109095136520801 : Int) * 1099511627776 < ((1413018700407 : Int)+1) * 137801515877134158549153641764941145829115003125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G039082P00LogArgument / pow2z q11EdgeS005G039082P00LogK)) = N3.frac (1413018700407) 1099511627776 := root129_rdn_cert (1413018700407 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P00LogDown = N3.frac (1413018700407) (1099511627776) := by simp only [q11EdgeS005G039082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1413018700407 : Int) * 1099511627776 = (1413018700407 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G039082P00LogArgument / pow2z q11EdgeS005G039082P00LogK)) = q11EdgeS005G039082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G039082P00LogUp_exact : rup (q11EdgeS005G039082P00LogArgument / pow2z q11EdgeS005G039082P00LogK) = q11EdgeS005G039082P00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G039082P00LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G039082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G039082P00LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G039082P00LogArgument = N3.frac (177093278470110946833951424566715156109095136520801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (137801515877134158549153641764941145829115003125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (177093278470110946833951424566715156109095136520801 : Int) * 8 * (137801515877134158549153641764941145829115003125000 : Int) = (177093278470110946833951424566715156109095136520801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082P00LogArgument / pow2z q11EdgeS005G039082P00LogK) = N3.frac (177093278470110946833951424566715156109095136520801) (137801515877134158549153641764941145829115003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (137801515877134158549153641764941145829115003125000 : Nat) := by decide +kernel
  have hInt25 : ((1413018700408 : Int)-1) * 137801515877134158549153641764941145829115003125000 < (177093278470110946833951424566715156109095136520801 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (177093278470110946833951424566715156109095136520801 : Int) * 1099511627776 ≤ (1413018700408 : Int) * 137801515877134158549153641764941145829115003125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G039082P00LogArgument / pow2z q11EdgeS005G039082P00LogK)) = N3.frac (1413018700408) 1099511627776 := root129_rup_cert (1413018700408 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G039082P00LogUp = N3.frac (176627337551) (137438953472) := by simp only [q11EdgeS005G039082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1413018700408 : Int) * 137438953472 = (176627337551 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G039082P00LogArgument / pow2z q11EdgeS005G039082P00LogK)) = q11EdgeS005G039082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G039082P00LogY_exact : logCoordinate q11EdgeS005G039082P00LogDown = q11EdgeS005G039082P00LogY := by
  have hBridge1 : q11EdgeS005G039082P00LogDown = N3.frac (1413018700407) (1099511627776) := by simp only [q11EdgeS005G039082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1413018700407 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (313507072631 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082P00LogDown - (1 : Rat)) = N3.frac (313507072631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1413018700407 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2512530328183 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P00LogDown + (1 : Rat)) = N3.frac (2512530328183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (313507072631 : Int) * 1099511627776 * (2512530328183 : Int) = (313507072631 : Int) * 1099511627776 * (2512530328183 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082P00LogDown - (1 : Rat)) / (q11EdgeS005G039082P00LogDown + (1 : Rat))) = N3.frac (313507072631) (2512530328183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082P00LogDown = ((q11EdgeS005G039082P00LogDown - (1 : Rat)) / (q11EdgeS005G039082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082P00LogDown = N3.frac (313507072631) (2512530328183) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (313507072631 : Int) * 2512530328183 = (313507072631 : Int) * 2512530328183 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082P00LogDown = q11EdgeS005G039082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082P00LogH0 : Rat := ((34920915590823687345142674206201764973619995033301128031432617397645268097762303205650749606549083572726754687685341602129059372 : Rat) / 34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785)
def q11EdgeS005G039082P00LogH1 : Rat := ((1851637315885990174304525203348604674538917518935028354166905619245068319289321770246457117958566120867 : Rat) / 5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065)
def q11EdgeS005G039082P00LogH2 : Rat := ((176304265416296799279327996879128901287921554815643195224703063218170769469792 : Rat) / 871708167876005371508283625701795056250530950620465454251884626345515584430585)
def q11EdgeS005G039082P00LogH3 : Rat := ((3993688156823261982376047358272876870893290410125135 : Rat) / 27617126265044274119865533963704389287892371572784853)
def q11EdgeS005G039082P00LogH4 : Rat := ((70325475311740042508255828 : Rat) / 624968056353897994724067411)
def q11EdgeS005G039082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P00LogP1 : Rat := ((98286684589659109262161 : Rat) / 6312808650039373684081489)
def q11EdgeS005G039082P00LogP2 : Rat := ((9660272367627133427240847864093124417826389921 : Rat) / 39851553052011939566905532415157848900277592457121)
def q11EdgeS005G039082P00LogP3 : Rat := ((949476143247167492513940811010647472592179107166282352005224597079281 : Rat) / 251575228824243974461265115642653695887599119948186278283372186535502333169)
def q11EdgeS005G039082P00LogP4 : Rat := ((93320862216740342124586831685862414478289183934623133748638109761803461536898522415530386241 : Rat) / 1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641)
def q11EdgeS005G039082P00LogP5 : Rat := ((9172198150331794006751120137611449396047041481454257091111891371010205226449246268949662395800143692271780856326801 : Rat) / 10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449)
def q11EdgeS005G039082P00LogP6 : Rat := ((901504946595515723995327559292991975271071460690628214326319378246305980264816107525046680844284795509340282145351646712464831555799476961 : Rat) / 63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561)
theorem q11EdgeS005G039082P00LogH6_exact : hsum (q11EdgeS005G039082P00LogY ^ 2) 6 0 = q11EdgeS005G039082P00LogH6 := by
  have hBridge1 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge8 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082P00LogH5_exact : hsum (q11EdgeS005G039082P00LogY ^ 2) 5 1 = q11EdgeS005G039082P00LogH5 := by
  have hBridge1 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge8 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98286684589659109262161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6312808650039373684081489 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH6)) = q11EdgeS005G039082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 5 0 q11EdgeS005G039082P00LogH6 q11EdgeS005G039082P00LogH5 q11EdgeS005G039082P00LogH6_exact hBridge32
theorem q11EdgeS005G039082P00LogH4_exact : hsum (q11EdgeS005G039082P00LogY ^ 2) 4 2 = q11EdgeS005G039082P00LogH4 := by
  have hBridge1 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge8 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P00LogH4 = N3.frac (70325475311740042508255828) (624968056353897994724067411) := by simp only [q11EdgeS005G039082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (69440895150433110524896379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98286684589659109262161 : Int) * (1 : Int) * (69440895150433110524896379 : Int) = (98286684589659109262161 : Int) * 6312808650039373684081489 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH5) = N3.frac (98286684589659109262161) (69440895150433110524896379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (69440895150433110524896379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (624968056353897994724067411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 69440895150433110524896379 + (98286684589659109262161 : Int) * 9) * (624968056353897994724067411 : Int) = (70325475311740042508255828 : Int) * 9 * 69440895150433110524896379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH5)) = N3.frac (70325475311740042508255828) (624968056353897994724067411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (624968056353897994724067411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (624968056353897994724067411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (70325475311740042508255828 : Int) * 624968056353897994724067411 = (70325475311740042508255828 : Int) * 624968056353897994724067411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH5)) = q11EdgeS005G039082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 4 1 q11EdgeS005G039082P00LogH5 q11EdgeS005G039082P00LogH4 q11EdgeS005G039082P00LogH5_exact hBridge32
theorem q11EdgeS005G039082P00LogH3_exact : hsum (q11EdgeS005G039082P00LogY ^ 2) 3 3 = q11EdgeS005G039082P00LogH3 := by
  have hBridge1 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge8 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P00LogH3 = N3.frac (3993688156823261982376047358272876870893290410125135) (27617126265044274119865533963704389287892371572784853) := by simp only [q11EdgeS005G039082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P00LogH4 = N3.frac (70325475311740042508255828) (624968056353897994724067411) := by simp only [q11EdgeS005G039082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (624968056353897994724067411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3945303752149182017123647709100627041127481653254979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98286684589659109262161 : Int) * (70325475311740042508255828 : Int) * (3945303752149182017123647709100627041127481653254979 : Int) = (6912057810582852178914235596035689966544108124308 : Int) * 6312808650039373684081489 * 624968056353897994724067411 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH4) = N3.frac (6912057810582852178914235596035689966544108124308) (3945303752149182017123647709100627041127481653254979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3945303752149182017123647709100627041127481653254979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27617126265044274119865533963704389287892371572784853 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3945303752149182017123647709100627041127481653254979 + (6912057810582852178914235596035689966544108124308 : Int) * 7) * (27617126265044274119865533963704389287892371572784853 : Int) = (3993688156823261982376047358272876870893290410125135 : Int) * 7 * 3945303752149182017123647709100627041127481653254979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH4)) = N3.frac (3993688156823261982376047358272876870893290410125135) (27617126265044274119865533963704389287892371572784853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27617126265044274119865533963704389287892371572784853 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27617126265044274119865533963704389287892371572784853 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3993688156823261982376047358272876870893290410125135 : Int) * 27617126265044274119865533963704389287892371572784853 = (3993688156823261982376047358272876870893290410125135 : Int) * 27617126265044274119865533963704389287892371572784853 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH4)) = q11EdgeS005G039082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 3 2 q11EdgeS005G039082P00LogH4 q11EdgeS005G039082P00LogH3 q11EdgeS005G039082P00LogH4_exact hBridge32
theorem q11EdgeS005G039082P00LogH2_exact : hsum (q11EdgeS005G039082P00LogY ^ 2) 2 4 = q11EdgeS005G039082P00LogH2 := by
  have hBridge1 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge8 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P00LogH2 = N3.frac (176304265416296799279327996879128901287921554815643195224703063218170769469792) (871708167876005371508283625701795056250530950620465454251884626345515584430585) := by simp only [q11EdgeS005G039082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P00LogH3 = N3.frac (3993688156823261982376047358272876870893290410125135) (27617126265044274119865533963704389287892371572784853) := by simp only [q11EdgeS005G039082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27617126265044274119865533963704389287892371572784853 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (174341633575201074301656725140359011250106190124093090850376925269103116886117 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98286684589659109262161 : Int) * (3993688156823261982376047358272876870893290410125135 : Int) * (174341633575201074301656725140359011250106190124093090850376925269103116886117 : Int) = (392526368219144995534254347753978007563072938310020874865227589813530516735 : Int) * 6312808650039373684081489 * 27617126265044274119865533963704389287892371572784853 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH3) = N3.frac (392526368219144995534254347753978007563072938310020874865227589813530516735) (174341633575201074301656725140359011250106190124093090850376925269103116886117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (174341633575201074301656725140359011250106190124093090850376925269103116886117 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (871708167876005371508283625701795056250530950620465454251884626345515584430585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 174341633575201074301656725140359011250106190124093090850376925269103116886117 + (392526368219144995534254347753978007563072938310020874865227589813530516735 : Int) * 5) * (871708167876005371508283625701795056250530950620465454251884626345515584430585 : Int) = (176304265416296799279327996879128901287921554815643195224703063218170769469792 : Int) * 5 * 174341633575201074301656725140359011250106190124093090850376925269103116886117 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH3)) = N3.frac (176304265416296799279327996879128901287921554815643195224703063218170769469792) (871708167876005371508283625701795056250530950620465454251884626345515584430585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (871708167876005371508283625701795056250530950620465454251884626345515584430585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (871708167876005371508283625701795056250530950620465454251884626345515584430585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (176304265416296799279327996879128901287921554815643195224703063218170769469792 : Int) * 871708167876005371508283625701795056250530950620465454251884626345515584430585 = (176304265416296799279327996879128901287921554815643195224703063218170769469792 : Int) * 871708167876005371508283625701795056250530950620465454251884626345515584430585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH3)) = q11EdgeS005G039082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 2 3 q11EdgeS005G039082P00LogH3 q11EdgeS005G039082P00LogH2 q11EdgeS005G039082P00LogH3_exact hBridge32
theorem q11EdgeS005G039082P00LogH1_exact : hsum (q11EdgeS005G039082P00LogY ^ 2) 1 5 = q11EdgeS005G039082P00LogH1 := by
  have hBridge1 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge8 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P00LogH1 = N3.frac (1851637315885990174304525203348604674538917518935028354166905619245068319289321770246457117958566120867) (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065) := by simp only [q11EdgeS005G039082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P00LogH2 = N3.frac (176304265416296799279327996879128901287921554815643195224703063218170769469792) (871708167876005371508283625701795056250530950620465454251884626345515584430585) := by simp only [q11EdgeS005G039082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (871708167876005371508283625701795056250530950620465454251884626345515584430585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98286684589659109262161 : Int) * (176304265416296799279327996879128901287921554815643195224703063218170769469792 : Int) * (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 : Int) = (17328361726783108065471925830014102470522974494367889350830327458491672227014922141468820230298140512 : Int) * 6312808650039373684081489 * 871708167876005371508283625701795056250530950620465454251884626345515584430585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH2) = N3.frac (17328361726783108065471925830014102470522974494367889350830327458491672227014922141468820230298140512) (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 + (17328361726783108065471925830014102470522974494367889350830327458491672227014922141468820230298140512 : Int) * 3) * (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 : Int) = (1851637315885990174304525203348604674538917518935028354166905619245068319289321770246457117958566120867 : Int) * 3 * 5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH2)) = N3.frac (1851637315885990174304525203348604674538917518935028354166905619245068319289321770246457117958566120867) (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1851637315885990174304525203348604674538917518935028354166905619245068319289321770246457117958566120867 : Int) * 5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 = (1851637315885990174304525203348604674538917518935028354166905619245068319289321770246457117958566120867 : Int) * 5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH2)) = q11EdgeS005G039082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 1 4 q11EdgeS005G039082P00LogH2 q11EdgeS005G039082P00LogH1 q11EdgeS005G039082P00LogH2_exact hBridge32
theorem q11EdgeS005G039082P00LogH0_exact : hsum (q11EdgeS005G039082P00LogY ^ 2) 0 6 = q11EdgeS005G039082P00LogH0 := by
  have hBridge1 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge8 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P00LogH0 = N3.frac (34920915590823687345142674206201764973619995033301128031432617397645268097762303205650749606549083572726754687685341602129059372) (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785) := by simp only [q11EdgeS005G039082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P00LogH1 = N3.frac (1851637315885990174304525203348604674538917518935028354166905619245068319289321770246457117958566120867) (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065) := by simp only [q11EdgeS005G039082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98286684589659109262161 : Int) * (1851637315885990174304525203348604674538917518935028354166905619245068319289321770246457117958566120867 : Int) * (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 : Int) = (181991292840929306650885390564708145647760112502557788498559339745884321544291055249709476783380812606498077277157180315613587 : Int) * 6312808650039373684081489 * 5502926862477621198717159832555771716205183633321981394448225875359729941186920544314964893184803941065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH1) = N3.frac (181991292840929306650885390564708145647760112502557788498559339745884321544291055249709476783380812606498077277157180315613587) (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 + (181991292840929306650885390564708145647760112502557788498559339745884321544291055249709476783380812606498077277157180315613587 : Int) * 1) * (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 : Int) = (34920915590823687345142674206201764973619995033301128031432617397645268097762303205650749606549083572726754687685341602129059372 : Int) * 1 * 34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH1)) = N3.frac (34920915590823687345142674206201764973619995033301128031432617397645268097762303205650749606549083572726754687685341602129059372) (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34920915590823687345142674206201764973619995033301128031432617397645268097762303205650749606549083572726754687685341602129059372 : Int) * 34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 = (34920915590823687345142674206201764973619995033301128031432617397645268097762303205650749606549083572726754687685341602129059372 : Int) * 34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P00LogY ^ 2) * q11EdgeS005G039082P00LogH1)) = q11EdgeS005G039082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 0 5 q11EdgeS005G039082P00LogH1 q11EdgeS005G039082P00LogH0 q11EdgeS005G039082P00LogH1_exact hBridge32
theorem q11EdgeS005G039082P00LogP0_exact : (q11EdgeS005G039082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P00LogP0 := by
  have hBridge1 : q11EdgeS005G039082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082P00LogP1_exact : (q11EdgeS005G039082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P00LogP1 := by
  have hBridge1 : q11EdgeS005G039082P00LogP1 = N3.frac (98286684589659109262161) (6312808650039373684081489) := by simp only [q11EdgeS005G039082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge10 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (98286684589659109262161 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 1 * 6312808650039373684081489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P00LogP0 * (q11EdgeS005G039082P00LogY ^ 2)) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (98286684589659109262161 : Int) * 6312808650039373684081489 = (98286684589659109262161 : Int) * 6312808650039373684081489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P00LogP0 * (q11EdgeS005G039082P00LogY ^ 2)) = q11EdgeS005G039082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 0 q11EdgeS005G039082P00LogP0 q11EdgeS005G039082P00LogP1 q11EdgeS005G039082P00LogP0_exact hBridge19
theorem q11EdgeS005G039082P00LogP2_exact : (q11EdgeS005G039082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P00LogP2 := by
  have hBridge1 : q11EdgeS005G039082P00LogP2 = N3.frac (9660272367627133427240847864093124417826389921) (39851553052011939566905532415157848900277592457121) := by simp only [q11EdgeS005G039082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P00LogP1 = N3.frac (98286684589659109262161) (6312808650039373684081489) := by simp only [q11EdgeS005G039082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge10 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge9.trans hBridge8
  have hInt11 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (39851553052011939566905532415157848900277592457121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (98286684589659109262161 : Int) * (98286684589659109262161 : Int) * (39851553052011939566905532415157848900277592457121 : Int) = (9660272367627133427240847864093124417826389921 : Int) * 6312808650039373684081489 * 6312808650039373684081489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P00LogP1 * (q11EdgeS005G039082P00LogY ^ 2)) = N3.frac (9660272367627133427240847864093124417826389921) (39851553052011939566905532415157848900277592457121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39851553052011939566905532415157848900277592457121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39851553052011939566905532415157848900277592457121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9660272367627133427240847864093124417826389921 : Int) * 39851553052011939566905532415157848900277592457121 = (9660272367627133427240847864093124417826389921 : Int) * 39851553052011939566905532415157848900277592457121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P00LogP1 * (q11EdgeS005G039082P00LogY ^ 2)) = q11EdgeS005G039082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 1 q11EdgeS005G039082P00LogP1 q11EdgeS005G039082P00LogP2 q11EdgeS005G039082P00LogP1_exact hBridge19
theorem q11EdgeS005G039082P00LogP3_exact : (q11EdgeS005G039082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P00LogP3 := by
  have hBridge1 : q11EdgeS005G039082P00LogP3 = N3.frac (949476143247167492513940811010647472592179107166282352005224597079281) (251575228824243974461265115642653695887599119948186278283372186535502333169) := by simp only [q11EdgeS005G039082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P00LogP2 = N3.frac (9660272367627133427240847864093124417826389921) (39851553052011939566905532415157848900277592457121) := by simp only [q11EdgeS005G039082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge10 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge9.trans hBridge8
  have hInt11 : (39851553052011939566905532415157848900277592457121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (251575228824243974461265115642653695887599119948186278283372186535502333169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9660272367627133427240847864093124417826389921 : Int) * (98286684589659109262161 : Int) * (251575228824243974461265115642653695887599119948186278283372186535502333169 : Int) = (949476143247167492513940811010647472592179107166282352005224597079281 : Int) * 39851553052011939566905532415157848900277592457121 * 6312808650039373684081489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P00LogP2 * (q11EdgeS005G039082P00LogY ^ 2)) = N3.frac (949476143247167492513940811010647472592179107166282352005224597079281) (251575228824243974461265115642653695887599119948186278283372186535502333169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (251575228824243974461265115642653695887599119948186278283372186535502333169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (251575228824243974461265115642653695887599119948186278283372186535502333169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (949476143247167492513940811010647472592179107166282352005224597079281 : Int) * 251575228824243974461265115642653695887599119948186278283372186535502333169 = (949476143247167492513940811010647472592179107166282352005224597079281 : Int) * 251575228824243974461265115642653695887599119948186278283372186535502333169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P00LogP2 * (q11EdgeS005G039082P00LogY ^ 2)) = q11EdgeS005G039082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 2 q11EdgeS005G039082P00LogP2 q11EdgeS005G039082P00LogP3 q11EdgeS005G039082P00LogP2_exact hBridge19
theorem q11EdgeS005G039082P00LogP4_exact : (q11EdgeS005G039082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P00LogP4 := by
  have hBridge1 : q11EdgeS005G039082P00LogP4 = N3.frac (93320862216740342124586831685862414478289183934623133748638109761803461536898522415530386241) (1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641) := by simp only [q11EdgeS005G039082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P00LogP3 = N3.frac (949476143247167492513940811010647472592179107166282352005224597079281) (251575228824243974461265115642653695887599119948186278283372186535502333169) := by simp only [q11EdgeS005G039082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge10 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge9.trans hBridge8
  have hInt11 : (251575228824243974461265115642653695887599119948186278283372186535502333169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (949476143247167492513940811010647472592179107166282352005224597079281 : Int) * (98286684589659109262161 : Int) * (1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641 : Int) = (93320862216740342124586831685862414478289183934623133748638109761803461536898522415530386241 : Int) * 251575228824243974461265115642653695887599119948186278283372186535502333169 * 6312808650039373684081489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P00LogP3 * (q11EdgeS005G039082P00LogY ^ 2)) = N3.frac (93320862216740342124586831685862414478289183934623133748638109761803461536898522415530386241) (1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (93320862216740342124586831685862414478289183934623133748638109761803461536898522415530386241 : Int) * 1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641 = (93320862216740342124586831685862414478289183934623133748638109761803461536898522415530386241 : Int) * 1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P00LogP3 * (q11EdgeS005G039082P00LogY ^ 2)) = q11EdgeS005G039082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 3 q11EdgeS005G039082P00LogP3 q11EdgeS005G039082P00LogP4 q11EdgeS005G039082P00LogP3_exact hBridge19
theorem q11EdgeS005G039082P00LogP5_exact : (q11EdgeS005G039082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P00LogP5 := by
  have hBridge1 : q11EdgeS005G039082P00LogP5 = N3.frac (9172198150331794006751120137611449396047041481454257091111891371010205226449246268949662395800143692271780856326801) (10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449) := by simp only [q11EdgeS005G039082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P00LogP4 = N3.frac (93320862216740342124586831685862414478289183934623133748638109761803461536898522415530386241) (1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641) := by simp only [q11EdgeS005G039082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge10 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge9.trans hBridge8
  have hInt11 : (1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (93320862216740342124586831685862414478289183934623133748638109761803461536898522415530386241 : Int) * (98286684589659109262161 : Int) * (10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449 : Int) = (9172198150331794006751120137611449396047041481454257091111891371010205226449246268949662395800143692271780856326801 : Int) * 1588146280657322135271907599583195300492116488693212523650281637910455971482516751606050474223608641 * 6312808650039373684081489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P00LogP4 * (q11EdgeS005G039082P00LogY ^ 2)) = N3.frac (9172198150331794006751120137611449396047041481454257091111891371010205226449246268949662395800143692271780856326801) (10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9172198150331794006751120137611449396047041481454257091111891371010205226449246268949662395800143692271780856326801 : Int) * 10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449 = (9172198150331794006751120137611449396047041481454257091111891371010205226449246268949662395800143692271780856326801 : Int) * 10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P00LogP4 * (q11EdgeS005G039082P00LogY ^ 2)) = q11EdgeS005G039082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 4 q11EdgeS005G039082P00LogP4 q11EdgeS005G039082P00LogP5 q11EdgeS005G039082P00LogP4_exact hBridge19
theorem q11EdgeS005G039082P00LogP6_exact : (q11EdgeS005G039082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P00LogP6 := by
  have hBridge1 : q11EdgeS005G039082P00LogP6 = N3.frac (901504946595515723995327559292991975271071460690628214326319378246305980264816107525046680844284795509340282145351646712464831555799476961) (63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561) := by simp only [q11EdgeS005G039082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P00LogP5 = N3.frac (9172198150331794006751120137611449396047041481454257091111891371010205226449246268949662395800143692271780856326801) (10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449) := by simp only [q11EdgeS005G039082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge10 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge9.trans hBridge8
  have hInt11 : (10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9172198150331794006751120137611449396047041481454257091111891371010205226449246268949662395800143692271780856326801 : Int) * (98286684589659109262161 : Int) * (63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561 : Int) = (901504946595515723995327559292991975271071460690628214326319378246305980264816107525046680844284795509340282145351646712464831555799476961 : Int) * 10025663578061402031310761562954417554970341968484435856546625702135464293280811587417327598777980594551300609064411088546449 * 6312808650039373684081489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P00LogP5 * (q11EdgeS005G039082P00LogY ^ 2)) = N3.frac (901504946595515723995327559292991975271071460690628214326319378246305980264816107525046680844284795509340282145351646712464831555799476961) (63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (901504946595515723995327559292991975271071460690628214326319378246305980264816107525046680844284795509340282145351646712464831555799476961 : Int) * 63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561 = (901504946595515723995327559292991975271071460690628214326319378246305980264816107525046680844284795509340282145351646712464831555799476961 : Int) * 63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P00LogP5 * (q11EdgeS005G039082P00LogY ^ 2)) = q11EdgeS005G039082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00LogY ^ 2) 5 q11EdgeS005G039082P00LogP5 q11EdgeS005G039082P00LogP6 q11EdgeS005G039082P00LogP5_exact hBridge19
def q11EdgeS005G039082P00LogPositive : QI := ⟨((-2010544213653 : Rat) / 1099511627776), ((-2010544213643 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P00LogPositive_exact : logPos q11EdgeS005G039082P00LogArgument q11EdgeS005G039082P00LogK = q11EdgeS005G039082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082P00LogArgument q11EdgeS005G039082P00LogK q11EdgeS005G039082P00LogDown q11EdgeS005G039082P00LogUp q11EdgeS005G039082P00LogY q11EdgeS005G039082P00LogH0 q11EdgeS005G039082P00LogP6 q11EdgeS005G039082P00LogPositive
    q11EdgeS005G039082P00LogDown_exact q11EdgeS005G039082P00LogUp_exact q11EdgeS005G039082P00LogY_exact q11EdgeS005G039082P00LogH0_exact q11EdgeS005G039082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P00LogDown = N3.frac (1413018700407) (1099511627776) := by simp only [q11EdgeS005G039082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P00LogUp = N3.frac (176627337551) (137438953472) := by simp only [q11EdgeS005G039082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P00LogY = N3.frac (313507072631) (2512530328183) := by simp only [q11EdgeS005G039082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082P00LogH0 = N3.frac (34920915590823687345142674206201764973619995033301128031432617397645268097762303205650749606549083572726754687685341602129059372) (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785) := by simp only [q11EdgeS005G039082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082P00LogP6 = N3.frac (901504946595515723995327559292991975271071460690628214326319378246305980264816107525046680844284795509340282145351646712464831555799476961) (63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561) := by simp only [q11EdgeS005G039082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1413018700407 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2512530328183 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2512530328183 ≤ (313507072631 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G039082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (313507072631 : Int) * (34920915590823687345142674206201764973619995033301128031432617397645268097762303205650749606549083572726754687685341602129059372 : Int) * (87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655 : Int) = (10947954020473382025628879927421267002225075581898996009444575633466009273898633599667793686519978216901335652589088110932720920773315247732 : Int) * 2512530328183 * 34738924297982758038491788815637056827972234920798570242934058057899383776218012150401040129765702760120256610408184421813445785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogH0) = N3.frac (10947954020473382025628879927421267002225075581898996009444575633466009273898633599667793686519978216901335652589088110932720920773315247732) (87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (10947954020473382025628879927421267002225075581898996009444575633466009273898633599667793686519978216901335652589088110932720920773315247732 : Int) * (87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655 : Int) = (21895908040946764051257759854842534004450151163797992018889151266932018547797267199335587373039956433802671305178176221865441841546630495464 : Int) * 1 * 87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogH0)) = N3.frac (21895908040946764051257759854842534004450151163797992018889151266932018547797267199335587373039956433802671305178176221865441841546630495464) (87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (159018285065507659925192394084923297374167953848933614845944440062971044707366488894197193310021154893624807777590715047902375365068058119201347004342246407616663 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (313507072631 : Int) * (901504946595515723995327559292991975271071460690628214326319378246305980264816107525046680844284795509340282145351646712464831555799476961 : Int) * (159018285065507659925192394084923297374167953848933614845944440062971044707366488894197193310021154893624807777590715047902375365068058119201347004342246407616663 : Int) = (282628176769526124261505706635903994200607956339928041009819244050767410362331356035713515423114669786995726473436791204920164319597207352884038154391 : Int) * 2512530328183 * 63290095757970716284816026708196600318437221264323621471753720193756846827565532146186575673951033615261406956436896619571639767162423697442677582561 := by decide +kernel
  have hBridge31 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) = N3.frac (282628176769526124261505706635903994200607956339928041009819244050767410362331356035713515423114669786995726473436791204920164319597207352884038154391) (159018285065507659925192394084923297374167953848933614845944440062971044707366488894197193310021154893624807777590715047902375365068058119201347004342246407616663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2512530328183 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (313507072631 : Int) * (313507072631 : Int) * (6312808650039373684081489 : Int) = (98286684589659109262161 : Int) * 2512530328183 * 2512530328183 := by decide +kernel
  have hBridge36 : (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) = N3.frac (98286684589659109262161) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G039082P00LogY ^ 2) = (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogY) := pow_two q11EdgeS005G039082P00LogY
  have hBridge38 : (q11EdgeS005G039082P00LogY ^ 2) = N3.frac (98286684589659109262161) (6312808650039373684081489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6312808650039373684081489 - (98286684589659109262161 : Int) * 1) * (6312808650039373684081489 : Int) = (6214521965449714574819328 : Int) * 1 * 6312808650039373684081489 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2)) = N3.frac (6214521965449714574819328) (6312808650039373684081489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (159018285065507659925192394084923297374167953848933614845944440062971044707366488894197193310021154893624807777590715047902375365068058119201347004342246407616663 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6312808650039373684081489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (156542464730271525557164562170745998848560999412797980388935890789276647452937145364103586038788557229068191143281327666235149548862904351315525174428974004043776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6214521965449714574819328 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (282628176769526124261505706635903994200607956339928041009819244050767410362331356035713515423114669786995726473436791204920164319597207352884038154391 : Int) * 6312808650039373684081489 * (156542464730271525557164562170745998848560999412797980388935890789276647452937145364103586038788557229068191143281327666235149548862904351315525174428974004043776 : Int) = (282628176769526124261505706635903994200607956339928041009819244050767410362331356035713515423114669786995726473436791204920164319597207352884038154391 : Int) * 159018285065507659925192394084923297374167953848933614845944440062971044707366488894197193310021154893624807777590715047902375365068058119201347004342246407616663 * (6214521965449714574819328 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) / ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2))) = N3.frac (282628176769526124261505706635903994200607956339928041009819244050767410362331356035713515423114669786995726473436791204920164319597207352884038154391) (156542464730271525557164562170745998848560999412797980388935890789276647452937145364103586038788557229068191143281327666235149548862904351315525174428974004043776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (156542464730271525557164562170745998848560999412797980388935890789276647452937145364103586038788557229068191143281327666235149548862904351315525174428974004043776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (78271232365135762778582281085372999424280499706398990194467945394638323726468572682051793019394278614534095571640663833117574774431452175657762587214487002021888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (282628176769526124261505706635903994200607956339928041009819244050767410362331356035713515423114669786995726473436791204920164319597207352884038154391 : Int) * (78271232365135762778582281085372999424280499706398990194467945394638323726468572682051793019394278614534095571640663833117574774431452175657762587214487002021888 : Int) = (282628176769526124261505706635903994200607956339928041009819244050767410362331356035713515423114669786995726473436791204920164319597207352884038154391 : Int) * 1 * 156542464730271525557164562170745998848560999412797980388935890789276647452937145364103586038788557229068191143281327666235149548862904351315525174428974004043776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) / ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2)))) = N3.frac (282628176769526124261505706635903994200607956339928041009819244050767410362331356035713515423114669786995726473436791204920164319597207352884038154391) (78271232365135762778582281085372999424280499706398990194467945394638323726468572682051793019394278614534095571640663833117574774431452175657762587214487002021888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS005G039082P00LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS005G039082P00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G039082P00LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G039082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((176627337551 : Int) * 1099511627776 - (1413018700407 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G039082P00LogUp - q11EdgeS005G039082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1413018700407 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1413018700407 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1413018700407 : Int) = (1 : Int) * 1099511627776 * (1413018700407 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G039082P00LogUp - q11EdgeS005G039082P00LogDown) / q11EdgeS005G039082P00LogDown) = N3.frac (1) (1413018700407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (78271232365135762778582281085372999424280499706398990194467945394638323726468572682051793019394278614534095571640663833117574774431452175657762587214487002021888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((21895908040946764051257759854842534004450151163797992018889151266932018547797267199335587373039956433802671305178176221865441841546630495464 : Int) * 78271232365135762778582281085372999424280499706398990194467945394638323726468572682051793019394278614534095571640663833117574774431452175657762587214487002021888 - (282628176769526124261505706635903994200607956339928041009819244050767410362331356035713515423114669786995726473436791204920164319597207352884038154391 : Int) * 87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655) * (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 : Int) = (7559588970665115572339910974935812920768432631023497701250376432217831993660222486713872688236054417612847547992517940890415956917425526537029965964346276584088809 : Int) * 87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655 * 78271232365135762778582281085372999424280499706398990194467945394638323726468572682051793019394278614534095571640663833117574774431452175657762587214487002021888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) / ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2))))) = N3.frac (7559588970665115572339910974935812920768432631023497701250376432217831993660222486713872688236054417612847547992517940890415956917425526537029965964346276584088809) (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G039082P00LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((7559588970665115572339910974935812920768432631023497701250376432217831993660222486713872688236054417612847547992517940890415956917425526537029965964346276584088809 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880) * (2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000 : Int) = (-5255049236991142097990162672463588319566643759848828283323979976775743059216303413325007204838034214033095396702140712649369465308529004831412315657378829957171806062809914042727 : Int) * 30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) / ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2))))) + ((q11EdgeS005G039082P00LogK : Rat) * L2.hi)) = N3.frac (-5255049236991142097990162672463588319566643759848828283323979976775743059216303413325007204838034214033095396702140712649369465308529004831412315657378829957171806062809914042727) (2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (78271232365135762778582281085372999424280499706398990194467945394638323726468572682051793019394278614534095571640663833117574774431452175657762587214487002021888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((21895908040946764051257759854842534004450151163797992018889151266932018547797267199335587373039956433802671305178176221865441841546630495464 : Int) * 78271232365135762778582281085372999424280499706398990194467945394638323726468572682051793019394278614534095571640663833117574774431452175657762587214487002021888 + (282628176769526124261505706635903994200607956339928041009819244050767410362331356035713515423114669786995726473436791204920164319597207352884038154391 : Int) * 87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655) * (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 : Int) = (7559588970882739268452446090617172314878078706557965827632121023795392811579313392692867832383553824488645843728504650274962286145214053063119815626066985962969879 : Int) * 87282600867135011939327255499303303274201300379966004704916286929041914334854507898803006912304774062782577265895050778928125042188128058655 * 78271232365135762778582281085372999424280499706398990194467945394638323726468572682051793019394278614534095571640663833117574774431452175657762587214487002021888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) / ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2))))) = N3.frac (7559588970882739268452446090617172314878078706557965827632121023795392811579313392692867832383553824488645843728504650274962286145214053063119815626066985962969879) (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1413018700407 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((7559588970882739268452446090617172314878078706557965827632121023795392811579313392692867832383553824488645843728504650274962286145214053063119815626066985962969879 : Int) * 1413018700407 + (1 : Int) * 30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880) * (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 : Int) = (7559588970904065542798211985301388071599056844917288241464803768047091874066238892123633838675097011958003977464857089463761565889996595171040690593754563264125719 : Int) * 30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 * 1413018700407 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) / ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2))))) + ((q11EdgeS005G039082P00LogUp - q11EdgeS005G039082P00LogDown) / q11EdgeS005G039082P00LogDown)) = N3.frac (7559588970904065542798211985301388071599056844917288241464803768047091874066238892123633838675097011958003977464857089463761565889996595171040690593754563264125719) (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G039082P00LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((7559588970904065542798211985301388071599056844917288241464803768047091874066238892123633838675097011958003977464857089463761565889996595171040690593754563264125719 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880) * (2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000 : Int) = (-5255049236968354053008329759661148920148777363083367662963655945614420397427303199478746331582961258349108136798257776136123645324301248773552749589313509566191884169858641794713 : Int) * 30134424460577268669754178217868604778347992386963611224870158976935754634690400482589940312466797266595626795081655575750266288156109087628238596077577495778426880 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) / ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2))))) + ((q11EdgeS005G039082P00LogUp - q11EdgeS005G039082P00LogDown) / q11EdgeS005G039082P00LogDown)) + ((q11EdgeS005G039082P00LogK : Rat) * L2.lo)) = N3.frac (-5255049236968354053008329759661148920148777363083367662963655945614420397427303199478746331582961258349108136798257776136123645324301248773552749589313509566191884169858641794713) (2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-2010544213653 : Int) * 2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000 ≤ (-5255049236991142097990162672463588319566643759848828283323979976775743059216303413325007204838034214033095396702140712649369465308529004831412315657378829957171806062809914042727 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-5255049236991142097990162672463588319566643759848828283323979976775743059216303413325007204838034214033095396702140712649369465308529004831412315657378829957171806062809914042727 : Int) * 1099511627776 < ((-2010544213653 : Int)+1) * 2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) / ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2))))) + ((q11EdgeS005G039082P00LogK : Rat) * L2.hi))) = N3.frac (-2010544213653) 1099511627776 := root129_rdn_cert (-2010544213653 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-2010544213643 : Int)-1) * 2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000 < (-5255049236968354053008329759661148920148777363083367662963655945614420397427303199478746331582961258349108136798257776136123645324301248773552749589313509566191884169858641794713 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-5255049236968354053008329759661148920148777363083367662963655945614420397427303199478746331582961258349108136798257776136123645324301248773552749589313509566191884169858641794713 : Int) * 1099511627776 ≤ (-2010544213643 : Int) * 2873842664773680560088556119715557554087447394081460115897193811124396766156234787234300643202476240787089042194524343085314396682368191492866382224805593088000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) / ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2))))) + ((q11EdgeS005G039082P00LogUp - q11EdgeS005G039082P00LogDown) / q11EdgeS005G039082P00LogDown)) + ((q11EdgeS005G039082P00LogK : Rat) * L2.lo))) = N3.frac (-2010544213643) 1099511627776 := root129_rup_cert (-2010544213643 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G039082P00LogPositive.lo = N3.frac (-2010544213653) (1099511627776) := by simp only [q11EdgeS005G039082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G039082P00LogPositive.hi = N3.frac (-2010544213643) (1099511627776) := by simp only [q11EdgeS005G039082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-2010544213653 : Int) * 1099511627776 = (-2010544213653 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) / ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2))))) + ((q11EdgeS005G039082P00LogK : Rat) * L2.hi))) = q11EdgeS005G039082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-2010544213643 : Int) * 1099511627776 = (-2010544213643 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P00LogY * q11EdgeS005G039082P00LogP6) / ((1 : Rat) - (q11EdgeS005G039082P00LogY ^ 2))))) + ((q11EdgeS005G039082P00LogUp - q11EdgeS005G039082P00LogDown) / q11EdgeS005G039082P00LogDown)) + ((q11EdgeS005G039082P00LogK : Rat) * L2.lo))) = q11EdgeS005G039082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G039082P00LogValue : QI := ⟨((-2010544213653 : Rat) / 1099511627776), ((-2010544213643 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P00LogValue_exact : logI q11EdgeS005G039082P00LogArgument = q11EdgeS005G039082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082P00LogArgument q11EdgeS005G039082P00LogK q11EdgeS005G039082P00LogPositive q11EdgeS005G039082P00LogValue q11EdgeS005G039082P00LogK_exact q11EdgeS005G039082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P00LogArgument = N3.frac (177093278470110946833951424566715156109095136520801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (177093278470110946833951424566715156109095136520801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P00LogPositive.lo = N3.frac (-2010544213653) (1099511627776) := by simp only [q11EdgeS005G039082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082P00LogPositive.hi = N3.frac (-2010544213643) (1099511627776) := by simp only [q11EdgeS005G039082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082P00LogValue.lo = N3.frac (-2010544213653) (1099511627776) := by simp only [q11EdgeS005G039082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082P00LogValue.hi = N3.frac (-2010544213643) (1099511627776) := by simp only [q11EdgeS005G039082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-2010544213653 : Int) * 1099511627776 = (-2010544213653 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P00LogPositive.lo = q11EdgeS005G039082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-2010544213643 : Int) * 1099511627776 = (-2010544213643 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082P00LogPositive.hi = q11EdgeS005G039082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082P00AtanMagnitude : Rat := ((4424964795899318155700283 : Rat) / 310994366790050000000000)
def q11EdgeS005G039082P00AtanReduced : Rat := ((310994366790050000000000 : Rat) / 4424964795899318155700283)
def q11EdgeS005G039082P00AtanRatio : Rat := ((310994366790050000000000 : Rat) / 4424964795899318155700283)
def q11EdgeS005G039082P00AtanDown : Rat := ((77275625509 : Rat) / 1099511627776)
def q11EdgeS005G039082P00AtanUp : Rat := ((38637812755 : Rat) / 549755813888)
def q11EdgeS005G039082P00AtanIndex : Nat := 0
theorem q11EdgeS005G039082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082P00AtanArgument = q11EdgeS005G039082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082P00AtanArgument = N3.frac (-4424964795899318155700283) (310994366790050000000000) := by simp only [q11EdgeS005G039082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4424964795899318155700283 : Int) * 1 < (0 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G039082P00AtanArgument) = N3.frac (4424964795899318155700283) (310994366790050000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4424964795899318155700283) (310994366790050000000000))
  have hBridge8 : q11EdgeS005G039082P00AtanMagnitude = N3.frac (4424964795899318155700283) (310994366790050000000000) := by simp only [q11EdgeS005G039082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4424964795899318155700283 : Int) * 310994366790050000000000 = (4424964795899318155700283 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G039082P00AtanArgument) = q11EdgeS005G039082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G039082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082P00AtanMagnitude = q11EdgeS005G039082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G039082P00AtanMagnitude = N3.frac (4424964795899318155700283) (310994366790050000000000) := by simp only [q11EdgeS005G039082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 310994366790050000000000 < (4424964795899318155700283 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4424964795899318155700283 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4424964795899318155700283 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 310994366790050000000000 * (4424964795899318155700283 : Int) = (310994366790050000000000 : Int) * 1 * (4424964795899318155700283 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082P00AtanMagnitude) = N3.frac (310994366790050000000000) (4424964795899318155700283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082P00AtanReduced = N3.frac (310994366790050000000000) (4424964795899318155700283) := by simp only [q11EdgeS005G039082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4424964795899318155700283 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4424964795899318155700283 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (310994366790050000000000 : Int) * 4424964795899318155700283 = (310994366790050000000000 : Int) * 4424964795899318155700283 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082P00AtanMagnitude) = q11EdgeS005G039082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082P00AtanIndex_exact : atIdx q11EdgeS005G039082P00AtanReduced = q11EdgeS005G039082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G039082P00AtanReduced = N3.frac (310994366790050000000000) (4424964795899318155700283) := by simp only [q11EdgeS005G039082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4424964795899318155700283 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (310994366790050000000000 : Int) * 8 < (1 : Int) * 4424964795899318155700283 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082P00AtanIndex]
theorem q11EdgeS005G039082P00AtanRatio_exact : (q11EdgeS005G039082P00AtanReduced - (q11EdgeS005G039082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082P00AtanReduced * ((q11EdgeS005G039082P00AtanIndex : Rat) / 4)) = q11EdgeS005G039082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G039082P00AtanReduced = N3.frac (310994366790050000000000) (4424964795899318155700283) := by simp only [q11EdgeS005G039082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4424964795899318155700283 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4424964795899318155700283 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((310994366790050000000000 : Int) * 1 - (0 : Int) * 4424964795899318155700283) * (4424964795899318155700283 : Int) = (310994366790050000000000 : Int) * 4424964795899318155700283 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P00AtanReduced - ((q11EdgeS005G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (310994366790050000000000) (4424964795899318155700283) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4424964795899318155700283 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (310994366790050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4424964795899318155700283 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P00AtanReduced * ((q11EdgeS005G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082P00AtanReduced * ((q11EdgeS005G039082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4424964795899318155700283 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4424964795899318155700283 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (310994366790050000000000 : Int) * 1 * (4424964795899318155700283 : Int) = (310994366790050000000000 : Int) * 4424964795899318155700283 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082P00AtanReduced - ((q11EdgeS005G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P00AtanReduced * ((q11EdgeS005G039082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (310994366790050000000000) (4424964795899318155700283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082P00AtanRatio = N3.frac (310994366790050000000000) (4424964795899318155700283) := by simp only [q11EdgeS005G039082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4424964795899318155700283 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4424964795899318155700283 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (310994366790050000000000 : Int) * 4424964795899318155700283 = (310994366790050000000000 : Int) * 4424964795899318155700283 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082P00AtanReduced - ((q11EdgeS005G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P00AtanReduced * ((q11EdgeS005G039082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082P00AtanDown_exact : rdn q11EdgeS005G039082P00AtanRatio = q11EdgeS005G039082P00AtanDown := by
  have hBridge1 : q11EdgeS005G039082P00AtanRatio = N3.frac (310994366790050000000000) (4424964795899318155700283) := by simp only [q11EdgeS005G039082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4424964795899318155700283 : Nat) := by decide +kernel
  have hInt3 : (77275625509 : Int) * 4424964795899318155700283 ≤ (310994366790050000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (310994366790050000000000 : Int) * 1099511627776 < ((77275625509 : Int)+1) * 4424964795899318155700283 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082P00AtanRatio) = N3.frac (77275625509) 1099511627776 := root129_rdn_cert (77275625509 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77275625509 : Int) * 1099511627776 = (77275625509 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082P00AtanRatio) = q11EdgeS005G039082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082P00AtanUp_exact : rup q11EdgeS005G039082P00AtanRatio = q11EdgeS005G039082P00AtanUp := by
  have hBridge1 : q11EdgeS005G039082P00AtanRatio = N3.frac (310994366790050000000000) (4424964795899318155700283) := by simp only [q11EdgeS005G039082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4424964795899318155700283 : Nat) := by decide +kernel
  have hInt3 : ((77275625510 : Int)-1) * 4424964795899318155700283 < (310994366790050000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (310994366790050000000000 : Int) * 1099511627776 ≤ (77275625510 : Int) * 4424964795899318155700283 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082P00AtanRatio) = N3.frac (77275625510) 1099511627776 := root129_rup_cert (77275625510 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P00AtanUp = N3.frac (38637812755) (549755813888) := by simp only [q11EdgeS005G039082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77275625510 : Int) * 549755813888 = (38637812755 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082P00AtanRatio) = q11EdgeS005G039082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082P00AtanH0 : Rat := ((8932807202163305655532595686931427639733968164659150470050825023741214143862451963756716063855467950772928576124732040704733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G039082P00AtanH1 : Rat := ((2459779043817082086865870745511754146991636682402966662609628305814465283167272706405595302011632347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G039082P00AtanH2 : Rat := ((1220121487990512345029321160020624953837258821993742448186123221882249656493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G039082P00AtanH3 : Rat := ((144135035801115022550227208790456815723806815634255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G039082P00AtanH4 : Rat := ((13244440315080656018186207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G039082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P00AtanP1 : Rat := ((5971522297807211509081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G039082P00AtanP2 : Rat := ((35659078553208719259396009378506825345464561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G039082P00AtanP3 : Rat := ((212938982699744786563670129184718941536140077248387564443815178441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G039082P00AtanP4 : Rat := ((1271569883263910046741696127255042008330379099606281392429241581776111387603412906922721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G039082P00AtanP5 : Rat := ((7593207911130551823891762458117034536303594409472107542357431516105136078767199908449913955953179610256729401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G039082P00AtanP6 : Rat := ((45343010353202209510993157307841346893277403483169457711603809211916199112987819175161550215890548018583398189342528062616671190481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G039082P00AtanH6_exact : hsum (-q11EdgeS005G039082P00AtanDown ^ 2) 6 0 = q11EdgeS005G039082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge8 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (-5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082P00AtanH5_exact : hsum (-q11EdgeS005G039082P00AtanDown ^ 2) 5 1 = q11EdgeS005G039082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge8 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (-5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5971522297807211509081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH6)) = q11EdgeS005G039082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P00AtanDown ^ 2) 5 0 q11EdgeS005G039082P00AtanH6 q11EdgeS005G039082P00AtanH5 q11EdgeS005G039082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6498b51d103c2381 : q11EdgeS005G039082P00AtanH4 = N3.frac (13244440315080656018186207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanH4_exact : hsum (-q11EdgeS005G039082P00AtanDown ^ 2) 4 2 = q11EdgeS005G039082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge8 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (-5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P00AtanH4 = N3.frac (13244440315080656018186207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6498b51d103c2381
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5971522297807211509081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5971522297807211509081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH5) = N3.frac (-5971522297807211509081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5971522297807211509081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13244440315080656018186207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH5)) = N3.frac (13244440315080656018186207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13244440315080656018186207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13244440315080656018186207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH5)) = q11EdgeS005G039082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P00AtanDown ^ 2) 4 1 q11EdgeS005G039082P00AtanH5 q11EdgeS005G039082P00AtanH4 q11EdgeS005G039082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2ba158190fc35427 : q11EdgeS005G039082P00AtanH3 = N3.frac (144135035801115022550227208790456815723806815634255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanH3_exact : hsum (-q11EdgeS005G039082P00AtanDown ^ 2) 3 3 = q11EdgeS005G039082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge8 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (-5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P00AtanH3 = N3.frac (144135035801115022550227208790456815723806815634255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ba158190fc35427
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P00AtanH4 = N3.frac (13244440315080656018186207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6498b51d103c2381
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5971522297807211509081 : Int) * (13244440315080656018186207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-79089470663480907419655664065029031732929445767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH4) = N3.frac (-79089470663480907419655664065029031732929445767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-79089470663480907419655664065029031732929445767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144135035801115022550227208790456815723806815634255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH4)) = N3.frac (144135035801115022550227208790456815723806815634255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144135035801115022550227208790456815723806815634255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144135035801115022550227208790456815723806815634255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH4)) = q11EdgeS005G039082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P00AtanDown ^ 2) 3 2 q11EdgeS005G039082P00AtanH4 q11EdgeS005G039082P00AtanH3 q11EdgeS005G039082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2e55ff57ca02f86a : q11EdgeS005G039082P00AtanH2 = N3.frac (1220121487990512345029321160020624953837258821993742448186123221882249656493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanH2_exact : hsum (-q11EdgeS005G039082P00AtanDown ^ 2) 2 4 = q11EdgeS005G039082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge8 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (-5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P00AtanH2 = N3.frac (1220121487990512345029321160020624953837258821993742448186123221882249656493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e55ff57ca02f86a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P00AtanH3 = N3.frac (144135035801115022550227208790456815723806815634255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ba158190fc35427
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5971522297807211509081 : Int) * (144135035801115022550227208790456815723806815634255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-860705580181599074380801598843515526237503708212297958429975122707169655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH3) = N3.frac (-860705580181599074380801598843515526237503708212297958429975122707169655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-860705580181599074380801598843515526237503708212297958429975122707169655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220121487990512345029321160020624953837258821993742448186123221882249656493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH3)) = N3.frac (1220121487990512345029321160020624953837258821993742448186123221882249656493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220121487990512345029321160020624953837258821993742448186123221882249656493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220121487990512345029321160020624953837258821993742448186123221882249656493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH3)) = q11EdgeS005G039082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P00AtanDown ^ 2) 2 3 q11EdgeS005G039082P00AtanH3 q11EdgeS005G039082P00AtanH2 q11EdgeS005G039082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b5a39770213929ae : q11EdgeS005G039082P00AtanH1 = N3.frac (2459779043817082086865870745511754146991636682402966662609628305814465283167272706405595302011632347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanH1_exact : hsum (-q11EdgeS005G039082P00AtanDown ^ 2) 1 5 = q11EdgeS005G039082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge8 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (-5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P00AtanH1 = N3.frac (2459779043817082086865870745511754146991636682402966662609628305814465283167272706405595302011632347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b5a39770213929ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P00AtanH2 = N3.frac (1220121487990512345029321160020624953837258821993742448186123221882249656493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e55ff57ca02f86a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5971522297807211509081 : Int) * (1220121487990512345029321160020624953837258821993742448186123221882249656493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7285982671569058300379325114078545374487040918967286679204751220198500109367128870925908400112933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH2) = N3.frac (-7285982671569058300379325114078545374487040918967286679204751220198500109367128870925908400112933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7285982671569058300379325114078545374487040918967286679204751220198500109367128870925908400112933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459779043817082086865870745511754146991636682402966662609628305814465283167272706405595302011632347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH2)) = N3.frac (2459779043817082086865870745511754146991636682402966662609628305814465283167272706405595302011632347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459779043817082086865870745511754146991636682402966662609628305814465283167272706405595302011632347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459779043817082086865870745511754146991636682402966662609628305814465283167272706405595302011632347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH2)) = q11EdgeS005G039082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P00AtanDown ^ 2) 1 4 q11EdgeS005G039082P00AtanH2 q11EdgeS005G039082P00AtanH1 q11EdgeS005G039082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1d2f282d31f78145 : q11EdgeS005G039082P00AtanH0 = N3.frac (8932807202163305655532595686931427639733968164659150470050825023741214143862451963756716063855467950772928576124732040704733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanH0_exact : hsum (-q11EdgeS005G039082P00AtanDown ^ 2) 0 6 = q11EdgeS005G039082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge8 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (-5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P00AtanH0 = N3.frac (8932807202163305655532595686931427639733968164659150470050825023741214143862451963756716063855467950772928576124732040704733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d2f282d31f78145
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P00AtanH1 = N3.frac (2459779043817082086865870745511754146991636682402966662609628305814465283167272706405595302011632347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b5a39770213929ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5971522297807211509081 : Int) * (2459779043817082086865870745511754146991636682402966662609628305814465283167272706405595302011632347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14688625407832607625164244059008504818462407494109001907409646672129866425902775635005085260209635152475914760838023843107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH1) = N3.frac (-14688625407832607625164244059008504818462407494109001907409646672129866425902775635005085260209635152475914760838023843107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14688625407832607625164244059008504818462407494109001907409646672129866425902775635005085260209635152475914760838023843107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932807202163305655532595686931427639733968164659150470050825023741214143862451963756716063855467950772928576124732040704733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH1)) = N3.frac (8932807202163305655532595686931427639733968164659150470050825023741214143862451963756716063855467950772928576124732040704733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932807202163305655532595686931427639733968164659150470050825023741214143862451963756716063855467950772928576124732040704733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932807202163305655532595686931427639733968164659150470050825023741214143862451963756716063855467950772928576124732040704733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P00AtanDown ^ 2)) * q11EdgeS005G039082P00AtanH1)) = q11EdgeS005G039082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P00AtanDown ^ 2) 0 5 q11EdgeS005G039082P00AtanH1 q11EdgeS005G039082P00AtanH0 q11EdgeS005G039082P00AtanH1_exact hBridge33
theorem q11EdgeS005G039082P00AtanP0_exact : (q11EdgeS005G039082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G039082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_923c28914d8b6beb : q11EdgeS005G039082P00AtanP1 = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanP1_exact : (q11EdgeS005G039082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G039082P00AtanP1 = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_923c28914d8b6beb
  have hBridge2 : q11EdgeS005G039082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge10 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5971522297807211509081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P00AtanP0 * (q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5971522297807211509081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5971522297807211509081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P00AtanP0 * (q11EdgeS005G039082P00AtanDown ^ 2)) = q11EdgeS005G039082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00AtanDown ^ 2) 0 q11EdgeS005G039082P00AtanP0 q11EdgeS005G039082P00AtanP1 q11EdgeS005G039082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0832ea42a63650d5 : q11EdgeS005G039082P00AtanP2 = N3.frac (35659078553208719259396009378506825345464561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanP2_exact : (q11EdgeS005G039082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G039082P00AtanP2 = N3.frac (35659078553208719259396009378506825345464561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0832ea42a63650d5
  have hBridge2 : q11EdgeS005G039082P00AtanP1 = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_923c28914d8b6beb
  have hBridge3 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge10 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5971522297807211509081 : Int) * (5971522297807211509081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (35659078553208719259396009378506825345464561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P00AtanP1 * (q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (35659078553208719259396009378506825345464561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35659078553208719259396009378506825345464561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (35659078553208719259396009378506825345464561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P00AtanP1 * (q11EdgeS005G039082P00AtanDown ^ 2)) = q11EdgeS005G039082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00AtanDown ^ 2) 1 q11EdgeS005G039082P00AtanP1 q11EdgeS005G039082P00AtanP2 q11EdgeS005G039082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e09d203777b8eb51 : q11EdgeS005G039082P00AtanP3 = N3.frac (212938982699744786563670129184718941536140077248387564443815178441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanP3_exact : (q11EdgeS005G039082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G039082P00AtanP3 = N3.frac (212938982699744786563670129184718941536140077248387564443815178441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e09d203777b8eb51
  have hBridge2 : q11EdgeS005G039082P00AtanP2 = N3.frac (35659078553208719259396009378506825345464561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0832ea42a63650d5
  have hBridge3 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge10 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35659078553208719259396009378506825345464561 : Int) * (5971522297807211509081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (212938982699744786563670129184718941536140077248387564443815178441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P00AtanP2 * (q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (212938982699744786563670129184718941536140077248387564443815178441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212938982699744786563670129184718941536140077248387564443815178441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (212938982699744786563670129184718941536140077248387564443815178441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P00AtanP2 * (q11EdgeS005G039082P00AtanDown ^ 2)) = q11EdgeS005G039082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00AtanDown ^ 2) 2 q11EdgeS005G039082P00AtanP2 q11EdgeS005G039082P00AtanP3 q11EdgeS005G039082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9395fc38bbe167c4 : q11EdgeS005G039082P00AtanP4 = N3.frac (1271569883263910046741696127255042008330379099606281392429241581776111387603412906922721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanP4_exact : (q11EdgeS005G039082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G039082P00AtanP4 = N3.frac (1271569883263910046741696127255042008330379099606281392429241581776111387603412906922721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9395fc38bbe167c4
  have hBridge2 : q11EdgeS005G039082P00AtanP3 = N3.frac (212938982699744786563670129184718941536140077248387564443815178441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e09d203777b8eb51
  have hBridge3 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge10 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212938982699744786563670129184718941536140077248387564443815178441 : Int) * (5971522297807211509081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1271569883263910046741696127255042008330379099606281392429241581776111387603412906922721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P00AtanP3 * (q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (1271569883263910046741696127255042008330379099606281392429241581776111387603412906922721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1271569883263910046741696127255042008330379099606281392429241581776111387603412906922721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1271569883263910046741696127255042008330379099606281392429241581776111387603412906922721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P00AtanP3 * (q11EdgeS005G039082P00AtanDown ^ 2)) = q11EdgeS005G039082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00AtanDown ^ 2) 3 q11EdgeS005G039082P00AtanP3 q11EdgeS005G039082P00AtanP4 q11EdgeS005G039082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c17ac7d3a8069fda : q11EdgeS005G039082P00AtanP5 = N3.frac (7593207911130551823891762458117034536303594409472107542357431516105136078767199908449913955953179610256729401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanP5_exact : (q11EdgeS005G039082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G039082P00AtanP5 = N3.frac (7593207911130551823891762458117034536303594409472107542357431516105136078767199908449913955953179610256729401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c17ac7d3a8069fda
  have hBridge2 : q11EdgeS005G039082P00AtanP4 = N3.frac (1271569883263910046741696127255042008330379099606281392429241581776111387603412906922721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9395fc38bbe167c4
  have hBridge3 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge10 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1271569883263910046741696127255042008330379099606281392429241581776111387603412906922721 : Int) * (5971522297807211509081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7593207911130551823891762458117034536303594409472107542357431516105136078767199908449913955953179610256729401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P00AtanP4 * (q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (7593207911130551823891762458117034536303594409472107542357431516105136078767199908449913955953179610256729401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7593207911130551823891762458117034536303594409472107542357431516105136078767199908449913955953179610256729401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7593207911130551823891762458117034536303594409472107542357431516105136078767199908449913955953179610256729401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P00AtanP4 * (q11EdgeS005G039082P00AtanDown ^ 2)) = q11EdgeS005G039082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00AtanDown ^ 2) 4 q11EdgeS005G039082P00AtanP4 q11EdgeS005G039082P00AtanP5 q11EdgeS005G039082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_22dca299cd9dbaf0 : q11EdgeS005G039082P00AtanP6 = N3.frac (45343010353202209510993157307841346893277403483169457711603809211916199112987819175161550215890548018583398189342528062616671190481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanP6_exact : (q11EdgeS005G039082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G039082P00AtanP6 = N3.frac (45343010353202209510993157307841346893277403483169457711603809211916199112987819175161550215890548018583398189342528062616671190481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22dca299cd9dbaf0
  have hBridge2 : q11EdgeS005G039082P00AtanP5 = N3.frac (7593207911130551823891762458117034536303594409472107542357431516105136078767199908449913955953179610256729401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c17ac7d3a8069fda
  have hBridge3 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77275625509 : Int) * (77275625509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5971522297807211509081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P00AtanDown ^ 2) = (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanDown) := pow_two q11EdgeS005G039082P00AtanDown
  have hBridge10 : (q11EdgeS005G039082P00AtanDown ^ 2) = N3.frac (5971522297807211509081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7593207911130551823891762458117034536303594409472107542357431516105136078767199908449913955953179610256729401 : Int) * (5971522297807211509081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (45343010353202209510993157307841346893277403483169457711603809211916199112987819175161550215890548018583398189342528062616671190481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P00AtanP5 * (q11EdgeS005G039082P00AtanDown ^ 2)) = N3.frac (45343010353202209510993157307841346893277403483169457711603809211916199112987819175161550215890548018583398189342528062616671190481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45343010353202209510993157307841346893277403483169457711603809211916199112987819175161550215890548018583398189342528062616671190481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (45343010353202209510993157307841346893277403483169457711603809211916199112987819175161550215890548018583398189342528062616671190481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P00AtanP5 * (q11EdgeS005G039082P00AtanDown ^ 2)) = q11EdgeS005G039082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P00AtanDown ^ 2) 5 q11EdgeS005G039082P00AtanP5 q11EdgeS005G039082P00AtanP6 q11EdgeS005G039082P00AtanP5_exact hBridge19
def q11EdgeS005G039082P00AtanSeries : QI := ⟨((10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451 : Rat) / (45045 * 2 ^ 520)), ((10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G039082P00AtanShifted : QI := ⟨((10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451 : Rat) / (45045 * 2 ^ 520)), ((10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G039082P00AtanPositive : QI := ⟨((4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G039082P00AtanValue : QI := ⟨((-412490014983 : Rat) / 274877906944), ((-824980029965 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ed02db9d0e46a9c7 : q11EdgeS005G039082P00AtanSeries.lo = N3.frac (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b423716382004ac1 : q11EdgeS005G039082P00AtanSeries.hi = N3.frac (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanSeries_exact : atser q11EdgeS005G039082P00AtanRatio = q11EdgeS005G039082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082P00AtanRatio q11EdgeS005G039082P00AtanDown q11EdgeS005G039082P00AtanUp q11EdgeS005G039082P00AtanH0 q11EdgeS005G039082P00AtanP6 q11EdgeS005G039082P00AtanSeries
    q11EdgeS005G039082P00AtanDown_exact q11EdgeS005G039082P00AtanUp_exact q11EdgeS005G039082P00AtanH0_exact q11EdgeS005G039082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P00AtanDown = N3.frac (77275625509) (1099511627776) := by simp only [q11EdgeS005G039082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P00AtanUp = N3.frac (38637812755) (549755813888) := by simp only [q11EdgeS005G039082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P00AtanH0 = N3.frac (8932807202163305655532595686931427639733968164659150470050825023741214143862451963756716063855467950772928576124732040704733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d2f282d31f78145
  have hBridge7 : q11EdgeS005G039082P00AtanP6 = N3.frac (45343010353202209510993157307841346893277403483169457711603809211916199112987819175161550215890548018583398189342528062616671190481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22dca299cd9dbaf0
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (77275625509 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (77275625509 : Int) * (8932807202163305655532595686931427639733968164659150470050825023741214143862451963756716063855467950772928576124732040704733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (690288264098469662498438618246021607650813892278728560353728874731112098310088888757765631334139672065880475743819391650472291751834097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanH0) = N3.frac (690288264098469662498438618246021607650813892278728560353728874731112098310088888757765631334139672065880475743819391650472291751834097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77275625509 : Int) * (45343010353202209510993157307841346893277403483169457711603809211916199112987819175161550215890548018583398189342528062616671190481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3503909487504763761122865242782274551711065221217295198508508084437920622945924692658393229059056089616832651164261873494089185535798961579829 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanP6) = N3.frac (3503909487504763761122865242782274551711065221217295198508508084437920622945924692658393229059056089616832651164261873494089185535798961579829) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3503909487504763761122865242782274551711065221217295198508508084437920622945924692658393229059056089616832651164261873494089185535798961579829 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3503909487504763761122865242782274551711065221217295198508508084437920622945924692658393229059056089616832651164261873494089185535798961579829 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanP6) / (13 : Rat)) = N3.frac (3503909487504763761122865242782274551711065221217295198508508084437920622945924692658393229059056089616832651164261873494089185535798961579829) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((690288264098469662498438618246021607650813892278728560353728874731112098310088888757765631334139672065880475743819391650472291751834097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3503909487504763761122865242782274551711065221217295198508508084437920622945924692658393229059056089616832651164261873494089185535798961579829 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanH0) - ((q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanP6) / (13 : Rat))) = N3.frac (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((690288264098469662498438618246021607650813892278728560353728874731112098310088888757765631334139672065880475743819391650472291751834097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3503909487504763761122865242782274551711065221217295198508508084437920622945924692658393229059056089616832651164261873494089185535798961579829 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10848594970792838653958511100877507708388268029472604705161659274760402406094578670912729824847712508935437311362040218283110454469336296498333067159159826787421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanH0) + ((q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanP6) / (13 : Rat))) = N3.frac (10848594970792838653958511100877507708388268029472604705161659274760402406094578670912729824847712508935437311362040218283110454469336296498333067159159826787421) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((38637812755 : Int) * 1099511627776 - (77275625509 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P00AtanUp - q11EdgeS005G039082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10848594970792838653958511100877507708388268029472604705161659274760402406094578670912729824847712508935437311362040218283110454469336296498333067159159826787421 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanH0) + ((q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P00AtanUp - q11EdgeS005G039082P00AtanDown)) = N3.frac (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082P00AtanSeries.lo = N3.frac (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed02db9d0e46a9c7
  have hBridge52 : q11EdgeS005G039082P00AtanSeries.hi = N3.frac (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b423716382004ac1
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanH0) - ((q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanP6) / (13 : Rat))) = q11EdgeS005G039082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanH0) + ((q11EdgeS005G039082P00AtanDown * q11EdgeS005G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P00AtanUp - q11EdgeS005G039082P00AtanDown)) = q11EdgeS005G039082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_346bc7da92e2b2bb : q11EdgeS005G039082P00AtanShifted.lo = N3.frac (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbe30924fcd9f67f : q11EdgeS005G039082P00AtanShifted.hi = N3.frac (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanShifted_exact : atanS q11EdgeS005G039082P00AtanReduced = q11EdgeS005G039082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082P00AtanReduced q11EdgeS005G039082P00AtanRatio q11EdgeS005G039082P00AtanIndex q11EdgeS005G039082P00AtanSeries q11EdgeS005G039082P00AtanShifted
    q11EdgeS005G039082P00AtanIndex_exact q11EdgeS005G039082P00AtanRatio_exact q11EdgeS005G039082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P00AtanSeries.lo = N3.frac (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed02db9d0e46a9c7
  have hBridge5 : q11EdgeS005G039082P00AtanSeries.hi = N3.frac (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b423716382004ac1
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082P00AtanSeries.lo) = N3.frac (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082P00AtanSeries.hi) = N3.frac (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082P00AtanShifted.lo = N3.frac (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_346bc7da92e2b2bb
  have hBridge17 : q11EdgeS005G039082P00AtanShifted.hi = N3.frac (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbe30924fcd9f67f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082P00AtanSeries.lo) = q11EdgeS005G039082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082P00AtanSeries.hi) = q11EdgeS005G039082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_89f3dc1e01ff3ab6 : q11EdgeS005G039082P00AtanPositive.lo = N3.frac (4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ca35fa0b117dc58 : q11EdgeS005G039082P00AtanPositive.hi = N3.frac (4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P00AtanPositive_exact : atanP q11EdgeS005G039082P00AtanMagnitude = q11EdgeS005G039082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082P00AtanMagnitude q11EdgeS005G039082P00AtanReduced q11EdgeS005G039082P00AtanShifted q11EdgeS005G039082P00AtanPositive
    q11EdgeS005G039082P00AtanReduced_exact q11EdgeS005G039082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P00AtanMagnitude = N3.frac (4424964795899318155700283) (310994366790050000000000) := by simp only [q11EdgeS005G039082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 310994366790050000000000 < (4424964795899318155700283 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082P00AtanShifted.lo = N3.frac (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_346bc7da92e2b2bb
  have hBridge24 : q11EdgeS005G039082P00AtanShifted.hi = N3.frac (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbe30924fcd9f67f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10848594970933457817407494970940091755604301205715050308498002900250853131340903540887866167206031697347932307202934622395474215797661750562806607970781667765341 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P00AtanShifted.hi) = N3.frac (4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10848594970792814371865762692864643126932135548309961347479676238904676742133553516122812809589592386270359932103339173632837886134552982460277304072356078572451 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P00AtanShifted.lo) = N3.frac (4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082P00AtanPositive.lo = N3.frac (4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89f3dc1e01ff3ab6
  have hBridge46 : q11EdgeS005G039082P00AtanPositive.hi = N3.frac (4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ca35fa0b117dc58
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P00AtanShifted.hi) = q11EdgeS005G039082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P00AtanShifted.lo) = q11EdgeS005G039082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082P00AtanValue_exact : atanI q11EdgeS005G039082P00AtanArgument = q11EdgeS005G039082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082P00AtanArgument q11EdgeS005G039082P00AtanMagnitude q11EdgeS005G039082P00AtanPositive q11EdgeS005G039082P00AtanValue
    q11EdgeS005G039082P00AtanMagnitude_exact q11EdgeS005G039082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P00AtanArgument = N3.frac (-4424964795899318155700283) (310994366790050000000000) := by simp only [q11EdgeS005G039082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4424964795899318155700283 : Int) * 1 < (0 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G039082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P00AtanPositive.lo = N3.frac (4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89f3dc1e01ff3ab6
  have hBridge10 : q11EdgeS005G039082P00AtanPositive.hi = N3.frac (4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ca35fa0b117dc58
  have hBridge11 : (-q11EdgeS005G039082P00AtanPositive.hi) = N3.frac (-4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-1649960059932 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 922834029706116488558470306615432359800937080585371098665181783731136603025063439216071402701319785692360087411351866862538686105389486525660319355955059014121546781898571776 rfl
  have hInt14 : (-4425354067837317007395566079196218408266613639420345883747815522261874643114960817356718732343756617557987751205556811154986343250867091606167231442713612531297319883184062249 : Int) * 1099511627776 < ((-1649960059932 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2026163568947517722136412291256551716431035738694825970180315409786670334155907867278266623475087269484873726319167001109665140316798664076083351149313779385878453218101428223 rfl
  have hBridge15 : (rdn (-q11EdgeS005G039082P00AtanPositive.hi)) = N3.frac (-1649960059932) 1099511627776 := root129_rdn_cert (-1649960059932 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G039082P00AtanPositive.lo) = N3.frac (-4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1649960059930 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (-4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 923343278312117332184282619010400377450139735703072510287036439044937638668921828749816407056138362807775312140891032705769549786749990773406119480473798719887251250262048767 rfl
  have hInt19 : (-4425354067834634446545140467612949157106934894891734846403873243512722185503442261886012072276068479487934190516897457901907556200053761790717808534463878039105366362200686807 : Int) * 1099511627776 ≤ (-1649960059930 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2025654320341516878510599978861583698781833083577124558558460754472869298512049477744521619120268692369458501589627835266434276635438159828337551024795039680112748749737951232 rfl
  have hBridge20 : (rup (-q11EdgeS005G039082P00AtanPositive.lo)) = N3.frac (-1649960059930) 1099511627776 := root129_rup_cert (-1649960059930 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P00AtanValue.lo = N3.frac (-412490014983) (274877906944) := by simp only [q11EdgeS005G039082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G039082P00AtanValue.hi = N3.frac (-824980029965) (549755813888) := by simp only [q11EdgeS005G039082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1649960059932 : Int) * 274877906944 = (-412490014983 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G039082P00AtanPositive.hi)) = q11EdgeS005G039082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1649960059930 : Int) * 549755813888 = (-824980029965 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G039082P00AtanPositive.lo)) = q11EdgeS005G039082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G039082P00 : EV := ⟨⟨((397580357519 : Rat) / 549755813888), ((795160715041 : Rat) / 1099511627776)⟩, ⟨((-2010544213653 : Rat) / 2199023255552), ((-2010544213643 : Rat) / 2199023255552)⟩, ⟨((-412490014983 : Rat) / 274877906944), ((-824980029965 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G039082P00AtU_exact : edge q11EdgeS005G039082P00U q11EdgeS005G039082Y = q11EdgeS005G039082P00 := by
  refine q11Edge082_exact q11EdgeS005G039082P00U q11EdgeS005G039082Y q11EdgeS005G039082P00LogArgument q11EdgeS005G039082P00AtanArgument q11EdgeS005G039082P00LogValue q11EdgeS005G039082P00AtanValue q11EdgeS005G039082P00
    q11EdgeS005G039082P00LogArgument_exact q11EdgeS005G039082P00AtanArgument_exact q11EdgeS005G039082P00LogValue_exact q11EdgeS005G039082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P00U = N3.frac (-13274894387697954467100849) (33202592173158307014245000) := by simp only [q11EdgeS005G039082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-13274894387697954467100849 : Int) * 1 < (0 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G039082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082P00LogValue.lo = N3.frac (-2010544213653) (1099511627776) := by simp only [q11EdgeS005G039082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082P00LogValue.hi = N3.frac (-2010544213643) (1099511627776) := by simp only [q11EdgeS005G039082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-2010544213653 : Int) * (2199023255552 : Int) = (-2010544213653 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.lo) = N3.frac (-2010544213653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-2010544213643 : Int) * (2199023255552 : Int) = (-2010544213643 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.hi) = N3.frac (-2010544213643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082P00AtanValue.lo = N3.frac (-412490014983) (274877906944) := by simp only [q11EdgeS005G039082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082P00AtanValue.hi = N3.frac (-824980029965) (549755813888) := by simp only [q11EdgeS005G039082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-2010544213643 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4209567469195 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.hi) - (1 : Rat)) = N3.frac (-4209567469195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-13274894387697954467100849 : Int) * (-4209567469195 : Int) * (14602654466676786960067551347867648000 : Int) = (11176312714290517465630413162753169311 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.hi) - (1 : Rat))) = N3.frac (11176312714290517465630413162753169311) (14602654466676786960067551347867648000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14260404752614049765690968113152 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (-412490014983 : Int) * (14260404752614049765690968113152 : Int) = (-601322207891514009915558515625 : Int) * 6640518434631661402849 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082P00AtanValue.lo) = N3.frac (-601322207891514009915558515625) (14260404752614049765690968113152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14260404752614049765690968113152 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((11176312714290517465630413162753169311 : Int) * 14260404752614049765690968113152 + (-601322207891514009915558515625 : Int) * 14602654466676786960067551347867648000) * (14602654466676786960067551347867648000 : Int) = (10560558773409607119476881242753169311 : Int) * 14602654466676786960067551347867648000 * 14260404752614049765690968113152 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P00AtanValue.lo)) = N3.frac (10560558773409607119476881242753169311) (14602654466676786960067551347867648000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-2010544213653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4209567469205 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.lo) - (1 : Rat)) = N3.frac (-4209567469205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-13274894387697954467100849 : Int) * (-4209567469205 : Int) * (14602654466676786960067551347867648000 : Int) = (11176312714317067254405809071687371009 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.lo) - (1 : Rat))) = N3.frac (11176312714317067254405809071687371009) (14602654466676786960067551347867648000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2193908423479084579337072017408 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (-824980029965 : Int) * (2193908423479084579337072017408 : Int) = (-92511108906274633364368359375 : Int) * 6640518434631661402849 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082P00AtanValue.hi) = N3.frac (-92511108906274633364368359375) (2193908423479084579337072017408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2193908423479084579337072017408 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((11176312714317067254405809071687371009 : Int) * 2193908423479084579337072017408 + (-92511108906274633364368359375 : Int) * 14602654466676786960067551347867648000) * (14602654466676786960067551347867648000 : Int) = (10560558773436903294732573271687371009 : Int) * 14602654466676786960067551347867648000 * 2193908423479084579337072017408 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P00AtanValue.hi)) = N3.frac (10560558773436903294732573271687371009) (14602654466676786960067551347867648000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14602654466676786960067551347867648000 : Nat) := by decide +kernel
  have hInt79 : (795160715038 : Int) * 14602654466676786960067551347867648000 ≤ (10560558773409607119476881242753169311 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (10560558773409607119476881242753169311 : Int) * 1099511627776 < ((795160715038 : Int)+1) * 14602654466676786960067551347867648000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P00AtanValue.lo))) = N3.frac (795160715038) 1099511627776 := root129_rdn_cert (795160715038 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14602654466676786960067551347867648000 : Nat) := by decide +kernel
  have hInt83 : ((795160715041 : Int)-1) * 14602654466676786960067551347867648000 < (10560558773436903294732573271687371009 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10560558773436903294732573271687371009 : Int) * 1099511627776 ≤ (795160715041 : Int) * 14602654466676786960067551347867648000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P00AtanValue.hi))) = N3.frac (795160715041) 1099511627776 := root129_rup_cert (795160715041 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082P00.g.lo = N3.frac (397580357519) (549755813888) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (795160715038 : Int) * 549755813888 = (397580357519 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P00AtanValue.lo))) = q11EdgeS005G039082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082P00.g.hi = N3.frac (795160715041) (1099511627776) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (795160715041 : Int) * 1099511627776 = (795160715041 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P00AtanValue.hi))) = q11EdgeS005G039082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082P00.l.lo = N3.frac (-2010544213653) (2199023255552) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2010544213653 : Int) * 2199023255552 = (-2010544213653 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.lo) = q11EdgeS005G039082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082P00.l.hi = N3.frac (-2010544213643) (2199023255552) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-2010544213643 : Int) * 2199023255552 = (-2010544213643 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P00LogValue.hi) = q11EdgeS005G039082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082P00.a.lo = N3.frac (-412490014983) (274877906944) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-412490014983 : Int) * 274877906944 = (-412490014983 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082P00AtanValue.lo = q11EdgeS005G039082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082P00.a.hi = N3.frac (-824980029965) (549755813888) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-824980029965 : Int) * 549755813888 = (-824980029965 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082P00AtanValue.hi = q11EdgeS005G039082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082P00_exact : edge (q11EdgeS005G039082X - pinnedEdge 0) q11EdgeS005G039082Y = q11EdgeS005G039082P00 := by
  rw [q11EdgeS005G039082P00U_exact]
  exact q11EdgeS005G039082P00AtU_exact

end Li2Lean.P0.Q11Data
end
