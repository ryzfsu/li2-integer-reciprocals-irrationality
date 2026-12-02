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

def q11EdgeS005G039082P05U : Rat := ((-17013257247960948175501987 : Rat) / 16601296086579153507122500)
def q11EdgeS005G039082P05LogArgument : Rat := ((289668536551689810378891390532925175608299440948169 : Rat) / 275603031754268317098307283529882291658230006250000)
def q11EdgeS005G039082P05AtanArgument : Rat := ((-17013257247960948175501987 : Rat) / 466491550185075000000000)
theorem q11EdgeS005G039082P05U_exact : q11EdgeS005G039082X - pinnedEdge 5 = q11EdgeS005G039082P05U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 32 - (28 : Int) * 33202592173158307014245000) * (16601296086579153507122500 : Int) = (-17013257247960948175501987 : Int) * 33202592173158307014245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X - pinnedEdge 5) = N3.frac (-17013257247960948175501987) (16601296086579153507122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082P05U = N3.frac (-17013257247960948175501987) (16601296086579153507122500) := by simp only [q11EdgeS005G039082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-17013257247960948175501987 : Int) * 16601296086579153507122500 = (-17013257247960948175501987 : Int) * 16601296086579153507122500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X - pinnedEdge 5) = q11EdgeS005G039082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082P05LogArgument_exact : q11EdgeS005G039082P05U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082P05LogArgument := by
  have hBridge1 : q11EdgeS005G039082P05U = N3.frac (-17013257247960948175501987) (16601296086579153507122500) := by simp only [q11EdgeS005G039082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17013257247960948175501987 : Int) * (-17013257247960948175501987 : Int) * (275603031754268317098307283529882291658230006250000 : Int) = (289450922185295736031624637777300175608299440948169 : Int) * 16601296086579153507122500 * 16601296086579153507122500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P05U * q11EdgeS005G039082P05U) = N3.frac (289450922185295736031624637777300175608299440948169) (275603031754268317098307283529882291658230006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05U ^ 2) = (q11EdgeS005G039082P05U * q11EdgeS005G039082P05U) := pow_two q11EdgeS005G039082P05U
  have hBridge8 : (q11EdgeS005G039082P05U ^ 2) = N3.frac (289450922185295736031624637777300175608299440948169) (275603031754268317098307283529882291658230006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (186596620074030000000 : Int) * (186596620074030000000 : Int) * (44096485080682930735729165364781166665316801 : Int) = (34818298623051895562680440900000000000000 : Int) * 6640518434631661402849 * 6640518434631661402849 := by decide +kernel
  have hBridge14 : (q11EdgeS005G039082Y * q11EdgeS005G039082Y) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G039082Y ^ 2) = (q11EdgeS005G039082Y * q11EdgeS005G039082Y) := pow_two q11EdgeS005G039082Y
  have hBridge16 : (q11EdgeS005G039082Y ^ 2) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := hBridge15.trans hBridge14
  have hInt17 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((289450922185295736031624637777300175608299440948169 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 275603031754268317098307283529882291658230006250000) * (275603031754268317098307283529882291658230006250000 : Int) = (289668536551689810378891390532925175608299440948169 : Int) * 275603031754268317098307283529882291658230006250000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082P05U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (289668536551689810378891390532925175608299440948169) (275603031754268317098307283529882291658230006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082P05LogArgument = N3.frac (289668536551689810378891390532925175608299440948169) (275603031754268317098307283529882291658230006250000) := by simp only [q11EdgeS005G039082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (289668536551689810378891390532925175608299440948169 : Int) * 275603031754268317098307283529882291658230006250000 = (289668536551689810378891390532925175608299440948169 : Int) * 275603031754268317098307283529882291658230006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082P05U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082P05AtanArgument_exact : q11EdgeS005G039082P05U / q11EdgeS005G039082Y = q11EdgeS005G039082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G039082P05U = N3.frac (-17013257247960948175501987) (16601296086579153507122500) := by simp only [q11EdgeS005G039082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17013257247960948175501987 : Int) * 6640518434631661402849 * (466491550185075000000000 : Int) = (-17013257247960948175501987 : Int) * 16601296086579153507122500 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P05U / q11EdgeS005G039082Y) = N3.frac (-17013257247960948175501987) (466491550185075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082P05AtanArgument = N3.frac (-17013257247960948175501987) (466491550185075000000000) := by simp only [q11EdgeS005G039082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-17013257247960948175501987 : Int) * 466491550185075000000000 = (-17013257247960948175501987 : Int) * 466491550185075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P05U / q11EdgeS005G039082Y) = q11EdgeS005G039082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082P05LogK : Int := 0
def q11EdgeS005G039082P05LogDown : Rat := ((1155625618891 : Rat) / 1099511627776)
def q11EdgeS005G039082P05LogUp : Rat := ((288906404723 : Rat) / 274877906944)
def q11EdgeS005G039082P05LogY : Rat := ((56113991115 : Rat) / 2255137246667)
theorem q11EdgeS005G039082P05LogK_exact : logRed q11EdgeS005G039082P05LogArgument = q11EdgeS005G039082P05LogK := by
  have hBridge1 : q11EdgeS005G039082P05LogArgument = N3.frac (289668536551689810378891390532925175608299440948169) (275603031754268317098307283529882291658230006250000) := by simp only [q11EdgeS005G039082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (275603031754268317098307283529882291658230006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-12096989886044414928735024108773834658424944720071 : Int) * 289668536551689810378891390532925175608299440948169 + (12714364332883684328680369460690999040000264984084 : Int) * 275603031754268317098307283529882291658230006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082P05LogArgument.num = (289668536551689810378891390532925175608299440948169 : Int) ∧ q11EdgeS005G039082P05LogArgument.den = (275603031754268317098307283529882291658230006250000 : Nat) := N3.canonical hInt2 (-12096989886044414928735024108773834658424944720071) (12714364332883684328680369460690999040000264984084) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 167 ≤ 289668536551689810378891390532925175608299440948169 := by decide +kernel
  have hInt6 : (289668536551689810378891390532925175608299440948169 : Nat) < 2 ^ (167 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 289668536551689810378891390532925175608299440948169 = 167 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 167 ≤ 275603031754268317098307283529882291658230006250000 := by decide +kernel
  have hInt9 : (275603031754268317098307283529882291658230006250000 : Nat) < 2 ^ (167 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 275603031754268317098307283529882291658230006250000 = 167 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (289668536551689810378891390532925175608299440948169 : Int) * 1 * (275603031754268317098307283529882291658230006250000 : Int) = (289668536551689810378891390532925175608299440948169 : Int) * 275603031754268317098307283529882291658230006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P05LogArgument / pow2z (0 : Int)) = N3.frac (289668536551689810378891390532925175608299440948169) (275603031754268317098307283529882291658230006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (275603031754268317098307283529882291658230006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (289668536551689810378891390532925175608299440948169 : Int) * 3 ≤ (4 : Int) * 275603031754268317098307283529882291658230006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G039082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (275603031754268317098307283529882291658230006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 275603031754268317098307283529882291658230006250000 ≤ (289668536551689810378891390532925175608299440948169 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (167 : Int) - 167 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 289668536551689810378891390532925175608299440948169 : Int) - (Nat.log2 275603031754268317098307283529882291658230006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G039082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G039082P05LogDown_exact : rdn (q11EdgeS005G039082P05LogArgument / pow2z q11EdgeS005G039082P05LogK) = q11EdgeS005G039082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G039082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P05LogArgument = N3.frac (289668536551689810378891390532925175608299440948169) (275603031754268317098307283529882291658230006250000) := by simp only [q11EdgeS005G039082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (289668536551689810378891390532925175608299440948169 : Int) * 1 * (275603031754268317098307283529882291658230006250000 : Int) = (289668536551689810378891390532925175608299440948169 : Int) * 275603031754268317098307283529882291658230006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P05LogArgument / pow2z q11EdgeS005G039082P05LogK) = N3.frac (289668536551689810378891390532925175608299440948169) (275603031754268317098307283529882291658230006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (275603031754268317098307283529882291658230006250000 : Nat) := by decide +kernel
  have hInt17 : (1155625618891 : Int) * 275603031754268317098307283529882291658230006250000 ≤ (289668536551689810378891390532925175608299440948169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (289668536551689810378891390532925175608299440948169 : Int) * 1099511627776 < ((1155625618891 : Int)+1) * 275603031754268317098307283529882291658230006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G039082P05LogArgument / pow2z q11EdgeS005G039082P05LogK)) = N3.frac (1155625618891) 1099511627776 := root129_rdn_cert (1155625618891 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082P05LogDown = N3.frac (1155625618891) (1099511627776) := by simp only [q11EdgeS005G039082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155625618891 : Int) * 1099511627776 = (1155625618891 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G039082P05LogArgument / pow2z q11EdgeS005G039082P05LogK)) = q11EdgeS005G039082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082P05LogUp_exact : rup (q11EdgeS005G039082P05LogArgument / pow2z q11EdgeS005G039082P05LogK) = q11EdgeS005G039082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G039082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P05LogArgument = N3.frac (289668536551689810378891390532925175608299440948169) (275603031754268317098307283529882291658230006250000) := by simp only [q11EdgeS005G039082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (289668536551689810378891390532925175608299440948169 : Int) * 1 * (275603031754268317098307283529882291658230006250000 : Int) = (289668536551689810378891390532925175608299440948169 : Int) * 275603031754268317098307283529882291658230006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P05LogArgument / pow2z q11EdgeS005G039082P05LogK) = N3.frac (289668536551689810378891390532925175608299440948169) (275603031754268317098307283529882291658230006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (275603031754268317098307283529882291658230006250000 : Nat) := by decide +kernel
  have hInt17 : ((1155625618892 : Int)-1) * 275603031754268317098307283529882291658230006250000 < (289668536551689810378891390532925175608299440948169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (289668536551689810378891390532925175608299440948169 : Int) * 1099511627776 ≤ (1155625618892 : Int) * 275603031754268317098307283529882291658230006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G039082P05LogArgument / pow2z q11EdgeS005G039082P05LogK)) = N3.frac (1155625618892) 1099511627776 := root129_rup_cert (1155625618892 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082P05LogUp = N3.frac (288906404723) (274877906944) := by simp only [q11EdgeS005G039082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155625618892 : Int) * 274877906944 = (288906404723 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G039082P05LogArgument / pow2z q11EdgeS005G039082P05LogK)) = q11EdgeS005G039082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082P05LogY_exact : logCoordinate q11EdgeS005G039082P05LogDown = q11EdgeS005G039082P05LogY := by
  have hBridge1 : q11EdgeS005G039082P05LogDown = N3.frac (1155625618891) (1099511627776) := by simp only [q11EdgeS005G039082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1155625618891 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56113991115 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082P05LogDown - (1 : Rat)) = N3.frac (56113991115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1155625618891 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2255137246667 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P05LogDown + (1 : Rat)) = N3.frac (2255137246667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (56113991115 : Int) * 1099511627776 * (2255137246667 : Int) = (56113991115 : Int) * 1099511627776 * (2255137246667 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082P05LogDown - (1 : Rat)) / (q11EdgeS005G039082P05LogDown + (1 : Rat))) = N3.frac (56113991115) (2255137246667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082P05LogDown = ((q11EdgeS005G039082P05LogDown - (1 : Rat)) / (q11EdgeS005G039082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082P05LogDown = N3.frac (56113991115) (2255137246667) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56113991115 : Int) * 2255137246667 = (56113991115 : Int) * 2255137246667 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082P05LogDown = q11EdgeS005G039082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082P05LogH0 : Rat := ((37429335793782247514438930774775377298514560880905041761686295191870835257985905040138356256889601867452860527812963496705764 : Rat) / 37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939)
def q11EdgeS005G039082P05LogH1 : Rat := ((7361018118644901685538259494953806837692782282299311399126930994851132151473302804307136814426308491 : Rat) / 22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353)
def q11EdgeS005G039082P05LogH2 : Rat := ((1447513657636073334085619734252525771543718280670000205628906178123432225184 : Rat) / 7234367344160401294721952733497462436265550592404229329091494246557415465295)
def q11EdgeS005G039082P05LogH3 : Rat := ((284638598414756172461589428537336736203489004004231 : Rat) / 1991510667916591023148647497343470660205630839702717)
def q11EdgeS005G039082P05LogH4 : Rat := ((55970423034342682319186804 : Rat) / 503478756129176942658280011)
def q11EdgeS005G039082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P05LogP1 : Rat := ((3148779998854298943225 : Rat) / 5085644001304817602608889)
def q11EdgeS005G039082P05LogP2 : Rat := ((9914815481184878854208661911495351773400625 : Rat) / 25863774908007675625307110355110008574099101814321)
def q11EdgeS005G039082P05LogP3 : Rat := ((31219572679485908264032504621261118648689503940214533602054515625 : Rat) / 131533951712007296267671867881772044295737283498258715074390804482862099369)
def q11EdgeS005G039082P05LogP4 : Rat := ((98303566025943340812669346439511838911091601447846494482322900141599894137276750390625 : Rat) / 668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041)
def q11EdgeS005G039082P05LogP5 : Rat := ((309536302518543373203442712046456830602069715351388871848423852731490361412560490242686087656823043447265625 : Rat) / 3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449)
def q11EdgeS005G039082P05LogP6 : Rat := ((974661718289702933769815106124784806803387464588937819518570388063147964516056743075267863662393735902868610270796034453369140625 : Rat) / 17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161)
theorem q11EdgeS005G039082P05LogH6_exact : hsum (q11EdgeS005G039082P05LogY ^ 2) 6 0 = q11EdgeS005G039082P05LogH6 := by
  have hBridge1 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge8 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082P05LogH5_exact : hsum (q11EdgeS005G039082P05LogY ^ 2) 5 1 = q11EdgeS005G039082P05LogH5 := by
  have hBridge1 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge8 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3148779998854298943225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5085644001304817602608889 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH6)) = q11EdgeS005G039082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 5 0 q11EdgeS005G039082P05LogH6 q11EdgeS005G039082P05LogH5 q11EdgeS005G039082P05LogH6_exact hBridge32
theorem q11EdgeS005G039082P05LogH4_exact : hsum (q11EdgeS005G039082P05LogY ^ 2) 4 2 = q11EdgeS005G039082P05LogH4 := by
  have hBridge1 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge8 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P05LogH4 = N3.frac (55970423034342682319186804) (503478756129176942658280011) := by simp only [q11EdgeS005G039082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55942084014352993628697779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3148779998854298943225 : Int) * (1 : Int) * (55942084014352993628697779 : Int) = (3148779998854298943225 : Int) * 5085644001304817602608889 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH5) = N3.frac (3148779998854298943225) (55942084014352993628697779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55942084014352993628697779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (503478756129176942658280011 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55942084014352993628697779 + (3148779998854298943225 : Int) * 9) * (503478756129176942658280011 : Int) = (55970423034342682319186804 : Int) * 9 * 55942084014352993628697779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH5)) = N3.frac (55970423034342682319186804) (503478756129176942658280011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503478756129176942658280011 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (503478756129176942658280011 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55970423034342682319186804 : Int) * 503478756129176942658280011 = (55970423034342682319186804 : Int) * 503478756129176942658280011 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH5)) = q11EdgeS005G039082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 4 1 q11EdgeS005G039082P05LogH5 q11EdgeS005G039082P05LogH4 q11EdgeS005G039082P05LogH5_exact hBridge32
theorem q11EdgeS005G039082P05LogH3_exact : hsum (q11EdgeS005G039082P05LogY ^ 2) 3 3 = q11EdgeS005G039082P05LogH3 := by
  have hBridge1 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge8 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P05LogH3 = N3.frac (284638598414756172461589428537336736203489004004231) (1991510667916591023148647497343470660205630839702717) := by simp only [q11EdgeS005G039082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P05LogH4 = N3.frac (55970423034342682319186804) (503478756129176942658280011) := by simp only [q11EdgeS005G039082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (503478756129176942658280011 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (284501523988084431878378213906210094315090119957531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3148779998854298943225 : Int) * (55970423034342682319186804 : Int) * (284501523988084431878378213906210094315090119957531 : Int) = (19582060953105797601602090160948841199840578100 : Int) * 5085644001304817602608889 * 503478756129176942658280011 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH4) = N3.frac (19582060953105797601602090160948841199840578100) (284501523988084431878378213906210094315090119957531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (284501523988084431878378213906210094315090119957531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1991510667916591023148647497343470660205630839702717 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 284501523988084431878378213906210094315090119957531 + (19582060953105797601602090160948841199840578100 : Int) * 7) * (1991510667916591023148647497343470660205630839702717 : Int) = (284638598414756172461589428537336736203489004004231 : Int) * 7 * 284501523988084431878378213906210094315090119957531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH4)) = N3.frac (284638598414756172461589428537336736203489004004231) (1991510667916591023148647497343470660205630839702717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1991510667916591023148647497343470660205630839702717 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1991510667916591023148647497343470660205630839702717 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (284638598414756172461589428537336736203489004004231 : Int) * 1991510667916591023148647497343470660205630839702717 = (284638598414756172461589428537336736203489004004231 : Int) * 1991510667916591023148647497343470660205630839702717 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH4)) = q11EdgeS005G039082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 3 2 q11EdgeS005G039082P05LogH4 q11EdgeS005G039082P05LogH3 q11EdgeS005G039082P05LogH4_exact hBridge32
theorem q11EdgeS005G039082P05LogH2_exact : hsum (q11EdgeS005G039082P05LogY ^ 2) 2 4 = q11EdgeS005G039082P05LogH2 := by
  have hBridge1 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge8 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P05LogH2 = N3.frac (1447513657636073334085619734252525771543718280670000205628906178123432225184) (7234367344160401294721952733497462436265550592404229329091494246557415465295) := by simp only [q11EdgeS005G039082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P05LogH3 = N3.frac (284638598414756172461589428537336736203489004004231) (1991510667916591023148647497343470660205630839702717) := by simp only [q11EdgeS005G039082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1991510667916591023148647497343470660205630839702717 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1446873468832080258944390546699492487253110118480845865818298849311483093059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3148779998854298943225 : Int) * (284638598414756172461589428537336736203489004004231 : Int) * (1446873468832080258944390546699492487253110118480845865818298849311483093059 : Int) = (128037760798615028245837510606656858121632437830867962121465762389826425 : Int) * 5085644001304817602608889 * 1991510667916591023148647497343470660205630839702717 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH3) = N3.frac (128037760798615028245837510606656858121632437830867962121465762389826425) (1446873468832080258944390546699492487253110118480845865818298849311483093059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1446873468832080258944390546699492487253110118480845865818298849311483093059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7234367344160401294721952733497462436265550592404229329091494246557415465295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1446873468832080258944390546699492487253110118480845865818298849311483093059 + (128037760798615028245837510606656858121632437830867962121465762389826425 : Int) * 5) * (7234367344160401294721952733497462436265550592404229329091494246557415465295 : Int) = (1447513657636073334085619734252525771543718280670000205628906178123432225184 : Int) * 5 * 1446873468832080258944390546699492487253110118480845865818298849311483093059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH3)) = N3.frac (1447513657636073334085619734252525771543718280670000205628906178123432225184) (7234367344160401294721952733497462436265550592404229329091494246557415465295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7234367344160401294721952733497462436265550592404229329091494246557415465295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7234367344160401294721952733497462436265550592404229329091494246557415465295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1447513657636073334085619734252525771543718280670000205628906178123432225184 : Int) * 7234367344160401294721952733497462436265550592404229329091494246557415465295 = (1447513657636073334085619734252525771543718280670000205628906178123432225184 : Int) * 7234367344160401294721952733497462436265550592404229329091494246557415465295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH3)) = q11EdgeS005G039082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 2 3 q11EdgeS005G039082P05LogH3 q11EdgeS005G039082P05LogH2 q11EdgeS005G039082P05LogH3_exact hBridge32
theorem q11EdgeS005G039082P05LogH1_exact : hsum (q11EdgeS005G039082P05LogY ^ 2) 1 5 = q11EdgeS005G039082P05LogH1 := by
  have hBridge1 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge8 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P05LogH1 = N3.frac (7361018118644901685538259494953806837692782282299311399126930994851132151473302804307136814426308491) (22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353) := by simp only [q11EdgeS005G039082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P05LogH2 = N3.frac (1447513657636073334085619734252525771543718280670000205628906178123432225184) (7234367344160401294721952733497462436265550592404229329091494246557415465295) := by simp only [q11EdgeS005G039082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7234367344160401294721952733497462436265550592404229329091494246557415465295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7358283377412961947298868161190049012128147772815328885332808785708178353987151884607206853567601451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3148779998854298943225 : Int) * (1447513657636073334085619734252525771543718280670000205628906178123432225184 : Int) * (7358283377412961947298868161190049012128147772815328885332808785708178353987151884607206853567601451 : Int) = (911580410646579413130444587919275188211503161327504598040736380984599162050306566643320286235680 : Int) * 5085644001304817602608889 * 7234367344160401294721952733497462436265550592404229329091494246557415465295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH2) = N3.frac (911580410646579413130444587919275188211503161327504598040736380984599162050306566643320286235680) (7358283377412961947298868161190049012128147772815328885332808785708178353987151884607206853567601451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7358283377412961947298868161190049012128147772815328885332808785708178353987151884607206853567601451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7358283377412961947298868161190049012128147772815328885332808785708178353987151884607206853567601451 + (911580410646579413130444587919275188211503161327504598040736380984599162050306566643320286235680 : Int) * 3) * (22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353 : Int) = (7361018118644901685538259494953806837692782282299311399126930994851132151473302804307136814426308491 : Int) * 3 * 7358283377412961947298868161190049012128147772815328885332808785708178353987151884607206853567601451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH2)) = N3.frac (7361018118644901685538259494953806837692782282299311399126930994851132151473302804307136814426308491) (22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7361018118644901685538259494953806837692782282299311399126930994851132151473302804307136814426308491 : Int) * 22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353 = (7361018118644901685538259494953806837692782282299311399126930994851132151473302804307136814426308491 : Int) * 22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH2)) = q11EdgeS005G039082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 1 4 q11EdgeS005G039082P05LogH2 q11EdgeS005G039082P05LogH1 q11EdgeS005G039082P05LogH2_exact hBridge32
theorem q11EdgeS005G039082P05LogH0_exact : hsum (q11EdgeS005G039082P05LogY ^ 2) 0 6 = q11EdgeS005G039082P05LogH0 := by
  have hBridge1 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge8 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P05LogH0 = N3.frac (37429335793782247514438930774775377298514560880905041761686295191870835257985905040138356256889601867452860527812963496705764) (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939) := by simp only [q11EdgeS005G039082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P05LogH1 = N3.frac (7361018118644901685538259494953806837692782282299311399126930994851132151473302804307136814426308491) (22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353) := by simp only [q11EdgeS005G039082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3148779998854298943225 : Int) * (7361018118644901685538259494953806837692782282299311399126930994851132151473302804307136814426308491 : Int) * (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 : Int) = (7726075541064389097305924846811161752109174907034861394574193443710939747584220738132694620811671326776083765499714807825 : Int) * 5085644001304817602608889 * 22074850132238885841896604483570147036384443318445986655998426357124535061961455653821620560702804353 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH1) = N3.frac (7726075541064389097305924846811161752109174907034861394574193443710939747584220738132694620811671326776083765499714807825) (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 + (7726075541064389097305924846811161752109174907034861394574193443710939747584220738132694620811671326776083765499714807825 : Int) * 1) * (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 : Int) = (37429335793782247514438930774775377298514560880905041761686295191870835257985905040138356256889601867452860527812963496705764 : Int) * 1 * 37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH1)) = N3.frac (37429335793782247514438930774775377298514560880905041761686295191870835257985905040138356256889601867452860527812963496705764) (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37429335793782247514438930774775377298514560880905041761686295191870835257985905040138356256889601867452860527812963496705764 : Int) * 37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 = (37429335793782247514438930774775377298514560880905041761686295191870835257985905040138356256889601867452860527812963496705764 : Int) * 37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P05LogY ^ 2) * q11EdgeS005G039082P05LogH1)) = q11EdgeS005G039082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 0 5 q11EdgeS005G039082P05LogH1 q11EdgeS005G039082P05LogH0 q11EdgeS005G039082P05LogH1_exact hBridge32
theorem q11EdgeS005G039082P05LogP0_exact : (q11EdgeS005G039082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P05LogP0 := by
  have hBridge1 : q11EdgeS005G039082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082P05LogP1_exact : (q11EdgeS005G039082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P05LogP1 := by
  have hBridge1 : q11EdgeS005G039082P05LogP1 = N3.frac (3148779998854298943225) (5085644001304817602608889) := by simp only [q11EdgeS005G039082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge10 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3148779998854298943225 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 1 * 5085644001304817602608889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P05LogP0 * (q11EdgeS005G039082P05LogY ^ 2)) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3148779998854298943225 : Int) * 5085644001304817602608889 = (3148779998854298943225 : Int) * 5085644001304817602608889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P05LogP0 * (q11EdgeS005G039082P05LogY ^ 2)) = q11EdgeS005G039082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 0 q11EdgeS005G039082P05LogP0 q11EdgeS005G039082P05LogP1 q11EdgeS005G039082P05LogP0_exact hBridge19
theorem q11EdgeS005G039082P05LogP2_exact : (q11EdgeS005G039082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P05LogP2 := by
  have hBridge1 : q11EdgeS005G039082P05LogP2 = N3.frac (9914815481184878854208661911495351773400625) (25863774908007675625307110355110008574099101814321) := by simp only [q11EdgeS005G039082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P05LogP1 = N3.frac (3148779998854298943225) (5085644001304817602608889) := by simp only [q11EdgeS005G039082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge10 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge9.trans hBridge8
  have hInt11 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25863774908007675625307110355110008574099101814321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3148779998854298943225 : Int) * (3148779998854298943225 : Int) * (25863774908007675625307110355110008574099101814321 : Int) = (9914815481184878854208661911495351773400625 : Int) * 5085644001304817602608889 * 5085644001304817602608889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P05LogP1 * (q11EdgeS005G039082P05LogY ^ 2)) = N3.frac (9914815481184878854208661911495351773400625) (25863774908007675625307110355110008574099101814321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25863774908007675625307110355110008574099101814321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25863774908007675625307110355110008574099101814321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9914815481184878854208661911495351773400625 : Int) * 25863774908007675625307110355110008574099101814321 = (9914815481184878854208661911495351773400625 : Int) * 25863774908007675625307110355110008574099101814321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P05LogP1 * (q11EdgeS005G039082P05LogY ^ 2)) = q11EdgeS005G039082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 1 q11EdgeS005G039082P05LogP1 q11EdgeS005G039082P05LogP2 q11EdgeS005G039082P05LogP1_exact hBridge19
theorem q11EdgeS005G039082P05LogP3_exact : (q11EdgeS005G039082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P05LogP3 := by
  have hBridge1 : q11EdgeS005G039082P05LogP3 = N3.frac (31219572679485908264032504621261118648689503940214533602054515625) (131533951712007296267671867881772044295737283498258715074390804482862099369) := by simp only [q11EdgeS005G039082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P05LogP2 = N3.frac (9914815481184878854208661911495351773400625) (25863774908007675625307110355110008574099101814321) := by simp only [q11EdgeS005G039082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge10 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge9.trans hBridge8
  have hInt11 : (25863774908007675625307110355110008574099101814321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (131533951712007296267671867881772044295737283498258715074390804482862099369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9914815481184878854208661911495351773400625 : Int) * (3148779998854298943225 : Int) * (131533951712007296267671867881772044295737283498258715074390804482862099369 : Int) = (31219572679485908264032504621261118648689503940214533602054515625 : Int) * 25863774908007675625307110355110008574099101814321 * 5085644001304817602608889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P05LogP2 * (q11EdgeS005G039082P05LogY ^ 2)) = N3.frac (31219572679485908264032504621261118648689503940214533602054515625) (131533951712007296267671867881772044295737283498258715074390804482862099369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131533951712007296267671867881772044295737283498258715074390804482862099369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (131533951712007296267671867881772044295737283498258715074390804482862099369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31219572679485908264032504621261118648689503940214533602054515625 : Int) * 131533951712007296267671867881772044295737283498258715074390804482862099369 = (31219572679485908264032504621261118648689503940214533602054515625 : Int) * 131533951712007296267671867881772044295737283498258715074390804482862099369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P05LogP2 * (q11EdgeS005G039082P05LogY ^ 2)) = q11EdgeS005G039082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 2 q11EdgeS005G039082P05LogP2 q11EdgeS005G039082P05LogP3 q11EdgeS005G039082P05LogP2_exact hBridge19
theorem q11EdgeS005G039082P05LogP4_exact : (q11EdgeS005G039082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P05LogP4 := by
  have hBridge1 : q11EdgeS005G039082P05LogP4 = N3.frac (98303566025943340812669346439511838911091601447846494482322900141599894137276750390625) (668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041) := by simp only [q11EdgeS005G039082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P05LogP3 = N3.frac (31219572679485908264032504621261118648689503940214533602054515625) (131533951712007296267671867881772044295737283498258715074390804482862099369) := by simp only [q11EdgeS005G039082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge10 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge9.trans hBridge8
  have hInt11 : (131533951712007296267671867881772044295737283498258715074390804482862099369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31219572679485908264032504621261118648689503940214533602054515625 : Int) * (3148779998854298943225 : Int) * (668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041 : Int) = (98303566025943340812669346439511838911091601447846494482322900141599894137276750390625 : Int) * 131533951712007296267671867881772044295737283498258715074390804482862099369 * 5085644001304817602608889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P05LogP3 * (q11EdgeS005G039082P05LogY ^ 2)) = N3.frac (98303566025943340812669346439511838911091601447846494482322900141599894137276750390625) (668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (98303566025943340812669346439511838911091601447846494482322900141599894137276750390625 : Int) * 668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041 = (98303566025943340812669346439511838911091601447846494482322900141599894137276750390625 : Int) * 668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P05LogP3 * (q11EdgeS005G039082P05LogY ^ 2)) = q11EdgeS005G039082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 3 q11EdgeS005G039082P05LogP3 q11EdgeS005G039082P05LogP4 q11EdgeS005G039082P05LogP3_exact hBridge19
theorem q11EdgeS005G039082P05LogP5_exact : (q11EdgeS005G039082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P05LogP5 := by
  have hBridge1 : q11EdgeS005G039082P05LogP5 = N3.frac (309536302518543373203442712046456830602069715351388871848423852731490361412560490242686087656823043447265625) (3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449) := by simp only [q11EdgeS005G039082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P05LogP4 = N3.frac (98303566025943340812669346439511838911091601447846494482322900141599894137276750390625) (668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041) := by simp only [q11EdgeS005G039082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge10 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge9.trans hBridge8
  have hInt11 : (668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (98303566025943340812669346439511838911091601447846494482322900141599894137276750390625 : Int) * (3148779998854298943225 : Int) * (3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449 : Int) = (309536302518543373203442712046456830602069715351388871848423852731490361412560490242686087656823043447265625 : Int) * 668934852492087449754442560108186273829831615710484444121164435064379850362468353146109713960691041 * 5085644001304817602608889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P05LogP4 * (q11EdgeS005G039082P05LogY ^ 2)) = N3.frac (309536302518543373203442712046456830602069715351388871848423852731490361412560490242686087656823043447265625) (3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (309536302518543373203442712046456830602069715351388871848423852731490361412560490242686087656823043447265625 : Int) * 3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449 = (309536302518543373203442712046456830602069715351388871848423852731490361412560490242686087656823043447265625 : Int) * 3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P05LogP4 * (q11EdgeS005G039082P05LogY ^ 2)) = q11EdgeS005G039082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 4 q11EdgeS005G039082P05LogP4 q11EdgeS005G039082P05LogP5 q11EdgeS005G039082P05LogP4_exact hBridge19
theorem q11EdgeS005G039082P05LogP6_exact : (q11EdgeS005G039082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P05LogP6 := by
  have hBridge1 : q11EdgeS005G039082P05LogP6 = N3.frac (974661718289702933769815106124784806803387464588937819518570388063147964516056743075267863662393735902868610270796034453369140625) (17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161) := by simp only [q11EdgeS005G039082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P05LogP5 = N3.frac (309536302518543373203442712046456830602069715351388871848423852731490361412560490242686087656823043447265625) (3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449) := by simp only [q11EdgeS005G039082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge10 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge9.trans hBridge8
  have hInt11 : (3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (309536302518543373203442712046456830602069715351388871848423852731490361412560490242686087656823043447265625 : Int) * (3148779998854298943225 : Int) * (17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161 : Int) = (974661718289702933769815106124784806803387464588937819518570388063147964516056743075267863662393735902868610270796034453369140625 : Int) * 3401964519840107556849238622720778739705677427818000627299247363493374938021665529036383960206253654193280404004314889263449 * 5085644001304817602608889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P05LogP5 * (q11EdgeS005G039082P05LogY ^ 2)) = N3.frac (974661718289702933769815106124784806803387464588937819518570388063147964516056743075267863662393735902868610270796034453369140625) (17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (974661718289702933769815106124784806803387464588937819518570388063147964516056743075267863662393735902868610270796034453369140625 : Int) * 17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161 = (974661718289702933769815106124784806803387464588937819518570388063147964516056743075267863662393735902868610270796034453369140625 : Int) * 17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P05LogP5 * (q11EdgeS005G039082P05LogY ^ 2)) = q11EdgeS005G039082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05LogY ^ 2) 5 q11EdgeS005G039082P05LogP5 q11EdgeS005G039082P05LogP6 q11EdgeS005G039082P05LogP5_exact hBridge19
def q11EdgeS005G039082P05LogPositive : QI := ⟨((54729018365 : Rat) / 1099511627776), ((54729018367 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P05LogPositive_exact : logPos q11EdgeS005G039082P05LogArgument q11EdgeS005G039082P05LogK = q11EdgeS005G039082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082P05LogArgument q11EdgeS005G039082P05LogK q11EdgeS005G039082P05LogDown q11EdgeS005G039082P05LogUp q11EdgeS005G039082P05LogY q11EdgeS005G039082P05LogH0 q11EdgeS005G039082P05LogP6 q11EdgeS005G039082P05LogPositive
    q11EdgeS005G039082P05LogDown_exact q11EdgeS005G039082P05LogUp_exact q11EdgeS005G039082P05LogY_exact q11EdgeS005G039082P05LogH0_exact q11EdgeS005G039082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P05LogDown = N3.frac (1155625618891) (1099511627776) := by simp only [q11EdgeS005G039082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P05LogUp = N3.frac (288906404723) (274877906944) := by simp only [q11EdgeS005G039082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P05LogY = N3.frac (56113991115) (2255137246667) := by simp only [q11EdgeS005G039082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082P05LogH0 = N3.frac (37429335793782247514438930774775377298514560880905041761686295191870835257985905040138356256889601867452860527812963496705764) (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939) := by simp only [q11EdgeS005G039082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082P05LogP6 = N3.frac (974661718289702933769815106124784806803387464588937819518570388063147964516056743075267863662393735902868610270796034453369140625) (17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161) := by simp only [q11EdgeS005G039082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1155625618891 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2255137246667 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2255137246667 ≤ (56113991115 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G039082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56113991115 : Int) * (37429335793782247514438930774775377298514560880905041761686295191870835257985905040138356256889601867452860527812963496705764 : Int) * (84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313 : Int) = (2100309416172648509269956995705845587849618771969232086573968715813907269894249808217557441369807776726137223339030844035966572865286860 : Int) * 2255137246667 * 37421609718241183125341624849928566136762451705998006900291720998427124318238320819400223562268790196126084444047463781897939 := by decide +kernel
  have hBridge21 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogH0) = N3.frac (2100309416172648509269956995705845587849618771969232086573968715813907269894249808217557441369807776726137223339030844035966572865286860) (84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2100309416172648509269956995705845587849618771969232086573968715813907269894249808217557441369807776726137223339030844035966572865286860 : Int) * (84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313 : Int) = (4200618832345297018539913991411691175699237543938464173147937431627814539788499616435114882739615553452274446678061688071933145730573720 : Int) * 1 * 84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogH0)) = N3.frac (4200618832345297018539913991411691175699237543938464173147937431627814539788499616435114882739615553452274446678061688071933145730573720) (84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39016536450814721009280638156497263752799951568157680930618844643490739695160032709518462756881291415385061302760500889041837334526784063368838673823997946779387 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56113991115 : Int) * (974661718289702933769815106124784806803387464588937819518570388063147964516056743075267863662393735902868610270796034453369140625 : Int) * (39016536450814721009280638156497263752799951568157680930618844643490739695160032709518462756881291415385061302760500889041837334526784063368838673823997946779387 : Int) = (54692159000239023421548838320278956730252275739846033931752532333277586939784343355761418677796593456085225699747846421293589838846435546875 : Int) * 2255137246667 * 17301180452976667144783258646479217538318425463183224435412315452959675558494114425177157681199562450943153438556358953207917489531412359038030198161 := by decide +kernel
  have hBridge31 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) = N3.frac (54692159000239023421548838320278956730252275739846033931752532333277586939784343355761418677796593456085225699747846421293589838846435546875) (39016536450814721009280638156497263752799951568157680930618844643490739695160032709518462756881291415385061302760500889041837334526784063368838673823997946779387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2255137246667 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (56113991115 : Int) * (56113991115 : Int) * (5085644001304817602608889 : Int) = (3148779998854298943225 : Int) * 2255137246667 * 2255137246667 := by decide +kernel
  have hBridge36 : (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) = N3.frac (3148779998854298943225) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G039082P05LogY ^ 2) = (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogY) := pow_two q11EdgeS005G039082P05LogY
  have hBridge38 : (q11EdgeS005G039082P05LogY ^ 2) = N3.frac (3148779998854298943225) (5085644001304817602608889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5085644001304817602608889 - (3148779998854298943225 : Int) * 1) * (5085644001304817602608889 : Int) = (5082495221305963303665664 : Int) * 1 * 5085644001304817602608889 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2)) = N3.frac (5082495221305963303665664) (5085644001304817602608889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39016536450814721009280638156497263752799951568157680930618844643490739695160032709518462756881291415385061302760500889041837334526784063368838673823997946779387 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5085644001304817602608889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (38992379335301056572559208515790832150149051527506636132871813143544684321378249762451465372170819092570853924750893046831479641647238764238436253044646936051712 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5082495221305963303665664 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (54692159000239023421548838320278956730252275739846033931752532333277586939784343355761418677796593456085225699747846421293589838846435546875 : Int) * 5085644001304817602608889 * (38992379335301056572559208515790832150149051527506636132871813143544684321378249762451465372170819092570853924750893046831479641647238764238436253044646936051712 : Int) = (54692159000239023421548838320278956730252275739846033931752532333277586939784343355761418677796593456085225699747846421293589838846435546875 : Int) * 39016536450814721009280638156497263752799951568157680930618844643490739695160032709518462756881291415385061302760500889041837334526784063368838673823997946779387 * (5082495221305963303665664 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) / ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2))) = N3.frac (54692159000239023421548838320278956730252275739846033931752532333277586939784343355761418677796593456085225699747846421293589838846435546875) (38992379335301056572559208515790832150149051527506636132871813143544684321378249762451465372170819092570853924750893046831479641647238764238436253044646936051712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38992379335301056572559208515790832150149051527506636132871813143544684321378249762451465372170819092570853924750893046831479641647238764238436253044646936051712 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19496189667650528286279604257895416075074525763753318066435906571772342160689124881225732686085409546285426962375446523415739820823619382119218126522323468025856 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (54692159000239023421548838320278956730252275739846033931752532333277586939784343355761418677796593456085225699747846421293589838846435546875 : Int) * (19496189667650528286279604257895416075074525763753318066435906571772342160689124881225732686085409546285426962375446523415739820823619382119218126522323468025856 : Int) = (54692159000239023421548838320278956730252275739846033931752532333277586939784343355761418677796593456085225699747846421293589838846435546875 : Int) * 1 * 38992379335301056572559208515790832150149051527506636132871813143544684321378249762451465372170819092570853924750893046831479641647238764238436253044646936051712 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) / ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2)))) = N3.frac (54692159000239023421548838320278956730252275739846033931752532333277586939784343355761418677796593456085225699747846421293589838846435546875) (19496189667650528286279604257895416075074525763753318066435906571772342160689124881225732686085409546285426962375446523415739820823619382119218126522323468025856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G039082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G039082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G039082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((288906404723 : Int) * 1099511627776 - (1155625618891 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G039082P05LogUp - q11EdgeS005G039082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1155625618891 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1155625618891 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1155625618891 : Int) = (1 : Int) * 1099511627776 * (1155625618891 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G039082P05LogUp - q11EdgeS005G039082P05LogDown) / q11EdgeS005G039082P05LogDown) = N3.frac (1) (1155625618891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19496189667650528286279604257895416075074525763753318066435906571772342160689124881225732686085409546285426962375446523415739820823619382119218126522323468025856 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4200618832345297018539913991411691175699237543938464173147937431627814539788499616435114882739615553452274446678061688071933145730573720 : Int) * 19496189667650528286279604257895416075074525763753318066435906571772342160689124881225732686085409546285426962375446523415739820823619382119218126522323468025856 - (54692159000239023421548838320278956730252275739846033931752532333277586939784343355761418677796593456085225699747846421293589838846435546875 : Int) * 84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313) * (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) = (10674812570961403766368002403909260522721379839738424339172117921795264781111669682855954668653654263676919246449278594738144950503217243305677566260586101359415 : Int) * 84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313 * 19496189667650528286279604257895416075074525763753318066435906571772342160689124881225732686085409546285426962375446523415739820823619382119218126522323468025856 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) / ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2))))) = N3.frac (10674812570961403766368002403909260522721379839738424339172117921795264781111669682855954668653654263676919246449278594738144950503217243305677566260586101359415) (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G039082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((10674812570961403766368002403909260522721379839738424339172117921795264781111669682855954668653654263676919246449278594738144950503217243305677566260586101359415 : Int) * 1 + (0 : Int) * 214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416) * (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) = (10674812570961403766368002403909260522721379839738424339172117921795264781111669682855954668653654263676919246449278594738144950503217243305677566260586101359415 : Int) * 214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) / ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2))))) + ((q11EdgeS005G039082P05LogK : Rat) * L2.lo)) = N3.frac (10674812570961403766368002403909260522721379839738424339172117921795264781111669682855954668653654263676919246449278594738144950503217243305677566260586101359415) (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19496189667650528286279604257895416075074525763753318066435906571772342160689124881225732686085409546285426962375446523415739820823619382119218126522323468025856 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4200618832345297018539913991411691175699237543938464173147937431627814539788499616435114882739615553452274446678061688071933145730573720 : Int) * 19496189667650528286279604257895416075074525763753318066435906571772342160689124881225732686085409546285426962375446523415739820823619382119218126522323468025856 + (54692159000239023421548838320278956730252275739846033931752532333277586939784343355761418677796593456085225699747846421293589838846435546875 : Int) * 84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313) * (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) = (10674812570961403767571229901914519037995454282784561387237667988071877527610225394188061581328909817503670457360803650772019915897669864574136542715207683390665 : Int) * 84390865905841471359131453817835933709289688309692902250513538891487893372682486304591643522539098150676861002728736890573721152061919313 * 19496189667650528286279604257895416075074525763753318066435906571772342160689124881225732686085409546285426962375446523415739820823619382119218126522323468025856 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) / ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2))))) = N3.frac (10674812570961403767571229901914519037995454282784561387237667988071877527610225394188061581328909817503670457360803650772019915897669864574136542715207683390665) (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1155625618891 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((10674812570961403767571229901914519037995454282784561387237667988071877527610225394188061581328909817503670457360803650772019915897669864574136542715207683390665 : Int) * 1155625618891 + (1 : Int) * 214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416) * (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) = (10674812571146981244254345695756690053733074597293373256769912229976149117367237666733652067585646587328538638065311144286596654050324130443002788560366486666441 : Int) * 214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 * 1155625618891 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) / ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2))))) + ((q11EdgeS005G039082P05LogUp - q11EdgeS005G039082P05LogDown) / q11EdgeS005G039082P05LogDown)) = N3.frac (10674812571146981244254345695756690053733074597293373256769912229976149117367237666733652067585646587328538638065311144286596654050324130443002788560366486666441) (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G039082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((10674812571146981244254345695756690053733074597293373256769912229976149117367237666733652067585646587328538638065311144286596654050324130443002788560366486666441 : Int) * 1 + (0 : Int) * 214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416) * (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Int) = (10674812571146981244254345695756690053733074597293373256769912229976149117367237666733652067585646587328538638065311144286596654050324130443002788560366486666441 : Int) * 214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) / ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2))))) + ((q11EdgeS005G039082P05LogUp - q11EdgeS005G039082P05LogDown) / q11EdgeS005G039082P05LogDown)) + ((q11EdgeS005G039082P05LogK : Rat) * L2.hi)) = N3.frac (10674812571146981244254345695756690053733074597293373256769912229976149117367237666733652067585646587328538638065311144286596654050324130443002788560366486666441) (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Nat) := by decide +kernel
  have hInt113 : (54729018365 : Int) * 214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 ≤ (10674812570961403766368002403909260522721379839738424339172117921795264781111669682855954668653654263676919246449278594738144950503217243305677566260586101359415 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (10674812570961403766368002403909260522721379839738424339172117921795264781111669682855954668653654263676919246449278594738144950503217243305677566260586101359415 : Int) * 1099511627776 < ((54729018365 : Int)+1) * 214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) / ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2))))) + ((q11EdgeS005G039082P05LogK : Rat) * L2.lo))) = N3.frac (54729018365) 1099511627776 := root129_rdn_cert (54729018365 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 : Nat) := by decide +kernel
  have hInt117 : ((54729018367 : Int)-1) * 214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 < (10674812571146981244254345695756690053733074597293373256769912229976149117367237666733652067585646587328538638065311144286596654050324130443002788560366486666441 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (10674812571146981244254345695756690053733074597293373256769912229976149117367237666733652067585646587328538638065311144286596654050324130443002788560366486666441 : Int) * 1099511627776 ≤ (54729018367 : Int) * 214458086344155811149075646836849576825819783401286498730794972289495763767580373693483059546939505009139696586129911757573138029059813203311399391745558148284416 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) / ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2))))) + ((q11EdgeS005G039082P05LogUp - q11EdgeS005G039082P05LogDown) / q11EdgeS005G039082P05LogDown)) + ((q11EdgeS005G039082P05LogK : Rat) * L2.hi))) = N3.frac (54729018367) 1099511627776 := root129_rup_cert (54729018367 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G039082P05LogPositive.lo = N3.frac (54729018365) (1099511627776) := by simp only [q11EdgeS005G039082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G039082P05LogPositive.hi = N3.frac (54729018367) (1099511627776) := by simp only [q11EdgeS005G039082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (54729018365 : Int) * 1099511627776 = (54729018365 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) / ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2))))) + ((q11EdgeS005G039082P05LogK : Rat) * L2.lo))) = q11EdgeS005G039082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (54729018367 : Int) * 1099511627776 = (54729018367 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P05LogY * q11EdgeS005G039082P05LogP6) / ((1 : Rat) - (q11EdgeS005G039082P05LogY ^ 2))))) + ((q11EdgeS005G039082P05LogUp - q11EdgeS005G039082P05LogDown) / q11EdgeS005G039082P05LogDown)) + ((q11EdgeS005G039082P05LogK : Rat) * L2.hi))) = q11EdgeS005G039082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G039082P05LogValue : QI := ⟨((54729018365 : Rat) / 1099511627776), ((54729018367 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P05LogValue_exact : logI q11EdgeS005G039082P05LogArgument = q11EdgeS005G039082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082P05LogArgument q11EdgeS005G039082P05LogK q11EdgeS005G039082P05LogPositive q11EdgeS005G039082P05LogValue q11EdgeS005G039082P05LogK_exact q11EdgeS005G039082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P05LogArgument = N3.frac (289668536551689810378891390532925175608299440948169) (275603031754268317098307283529882291658230006250000) := by simp only [q11EdgeS005G039082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (275603031754268317098307283529882291658230006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 275603031754268317098307283529882291658230006250000 < (289668536551689810378891390532925175608299440948169 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P05LogPositive.lo = N3.frac (54729018365) (1099511627776) := by simp only [q11EdgeS005G039082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082P05LogPositive.hi = N3.frac (54729018367) (1099511627776) := by simp only [q11EdgeS005G039082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082P05LogValue.lo = N3.frac (54729018365) (1099511627776) := by simp only [q11EdgeS005G039082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082P05LogValue.hi = N3.frac (54729018367) (1099511627776) := by simp only [q11EdgeS005G039082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (54729018365 : Int) * 1099511627776 = (54729018365 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P05LogPositive.lo = q11EdgeS005G039082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (54729018367 : Int) * 1099511627776 = (54729018367 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082P05LogPositive.hi = q11EdgeS005G039082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082P05AtanMagnitude : Rat := ((17013257247960948175501987 : Rat) / 466491550185075000000000)
def q11EdgeS005G039082P05AtanReduced : Rat := ((466491550185075000000000 : Rat) / 17013257247960948175501987)
def q11EdgeS005G039082P05AtanRatio : Rat := ((466491550185075000000000 : Rat) / 17013257247960948175501987)
def q11EdgeS005G039082P05AtanDown : Rat := ((30147835667 : Rat) / 1099511627776)
def q11EdgeS005G039082P05AtanUp : Rat := ((7536958917 : Rat) / 274877906944)
def q11EdgeS005G039082P05AtanIndex : Nat := 0
theorem q11EdgeS005G039082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082P05AtanArgument = q11EdgeS005G039082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082P05AtanArgument = N3.frac (-17013257247960948175501987) (466491550185075000000000) := by simp only [q11EdgeS005G039082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (466491550185075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-17013257247960948175501987 : Int) * 1 < (0 : Int) * 466491550185075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G039082P05AtanArgument) = N3.frac (17013257247960948175501987) (466491550185075000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-17013257247960948175501987) (466491550185075000000000))
  have hBridge8 : q11EdgeS005G039082P05AtanMagnitude = N3.frac (17013257247960948175501987) (466491550185075000000000) := by simp only [q11EdgeS005G039082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17013257247960948175501987 : Int) * 466491550185075000000000 = (17013257247960948175501987 : Int) * 466491550185075000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G039082P05AtanArgument) = q11EdgeS005G039082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G039082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082P05AtanMagnitude = q11EdgeS005G039082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G039082P05AtanMagnitude = N3.frac (17013257247960948175501987) (466491550185075000000000) := by simp only [q11EdgeS005G039082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (466491550185075000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 466491550185075000000000 < (17013257247960948175501987 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (17013257247960948175501987 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (17013257247960948175501987 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 466491550185075000000000 * (17013257247960948175501987 : Int) = (466491550185075000000000 : Int) * 1 * (17013257247960948175501987 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082P05AtanMagnitude) = N3.frac (466491550185075000000000) (17013257247960948175501987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082P05AtanReduced = N3.frac (466491550185075000000000) (17013257247960948175501987) := by simp only [q11EdgeS005G039082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (17013257247960948175501987 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17013257247960948175501987 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (466491550185075000000000 : Int) * 17013257247960948175501987 = (466491550185075000000000 : Int) * 17013257247960948175501987 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082P05AtanMagnitude) = q11EdgeS005G039082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082P05AtanIndex_exact : atIdx q11EdgeS005G039082P05AtanReduced = q11EdgeS005G039082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G039082P05AtanReduced = N3.frac (466491550185075000000000) (17013257247960948175501987) := by simp only [q11EdgeS005G039082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (17013257247960948175501987 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (466491550185075000000000 : Int) * 8 < (1 : Int) * 17013257247960948175501987 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082P05AtanIndex]
theorem q11EdgeS005G039082P05AtanRatio_exact : (q11EdgeS005G039082P05AtanReduced - (q11EdgeS005G039082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082P05AtanReduced * ((q11EdgeS005G039082P05AtanIndex : Rat) / 4)) = q11EdgeS005G039082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G039082P05AtanReduced = N3.frac (466491550185075000000000) (17013257247960948175501987) := by simp only [q11EdgeS005G039082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (17013257247960948175501987 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17013257247960948175501987 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((466491550185075000000000 : Int) * 1 - (0 : Int) * 17013257247960948175501987) * (17013257247960948175501987 : Int) = (466491550185075000000000 : Int) * 17013257247960948175501987 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P05AtanReduced - ((q11EdgeS005G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (466491550185075000000000) (17013257247960948175501987) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (17013257247960948175501987 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (466491550185075000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17013257247960948175501987 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P05AtanReduced * ((q11EdgeS005G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082P05AtanReduced * ((q11EdgeS005G039082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17013257247960948175501987 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17013257247960948175501987 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (466491550185075000000000 : Int) * 1 * (17013257247960948175501987 : Int) = (466491550185075000000000 : Int) * 17013257247960948175501987 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082P05AtanReduced - ((q11EdgeS005G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P05AtanReduced * ((q11EdgeS005G039082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (466491550185075000000000) (17013257247960948175501987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082P05AtanRatio = N3.frac (466491550185075000000000) (17013257247960948175501987) := by simp only [q11EdgeS005G039082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (17013257247960948175501987 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (17013257247960948175501987 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (466491550185075000000000 : Int) * 17013257247960948175501987 = (466491550185075000000000 : Int) * 17013257247960948175501987 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082P05AtanReduced - ((q11EdgeS005G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P05AtanReduced * ((q11EdgeS005G039082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082P05AtanDown_exact : rdn q11EdgeS005G039082P05AtanRatio = q11EdgeS005G039082P05AtanDown := by
  have hBridge1 : q11EdgeS005G039082P05AtanRatio = N3.frac (466491550185075000000000) (17013257247960948175501987) := by simp only [q11EdgeS005G039082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (17013257247960948175501987 : Nat) := by decide +kernel
  have hInt3 : (30147835667 : Int) * 17013257247960948175501987 ≤ (466491550185075000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (466491550185075000000000 : Int) * 1099511627776 < ((30147835667 : Int)+1) * 17013257247960948175501987 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082P05AtanRatio) = N3.frac (30147835667) 1099511627776 := root129_rdn_cert (30147835667 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30147835667 : Int) * 1099511627776 = (30147835667 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082P05AtanRatio) = q11EdgeS005G039082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082P05AtanUp_exact : rup q11EdgeS005G039082P05AtanRatio = q11EdgeS005G039082P05AtanUp := by
  have hBridge1 : q11EdgeS005G039082P05AtanRatio = N3.frac (466491550185075000000000) (17013257247960948175501987) := by simp only [q11EdgeS005G039082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (17013257247960948175501987 : Nat) := by decide +kernel
  have hInt3 : ((30147835668 : Int)-1) * 17013257247960948175501987 < (466491550185075000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (466491550185075000000000 : Int) * 1099511627776 ≤ (30147835668 : Int) * 17013257247960948175501987 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082P05AtanRatio) = N3.frac (30147835668) 1099511627776 := root129_rup_cert (30147835668 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P05AtanUp = N3.frac (7536958917) (274877906944) := by simp only [q11EdgeS005G039082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30147835668 : Int) * 274877906944 = (7536958917 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082P05AtanRatio) = q11EdgeS005G039082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082P05AtanH0 : Rat := ((8945254542852283060332550540818410133873991990130899139480155314833984165520961335508584028043957985155244148617695968310893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G039082P05AtanH1 : Rat := ((2465952753668910314864579005985654548878234006281241295340136716769905910448786056340968148990810523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G039082P05AtanH2 : Rat := ((1223767868310791852104116358903500322663133108418921466452934683758389030813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G039082P05AtanH3 : Rat := ((144604107848055543089795514658880192582203109987119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G039082P05AtanH4 : Rat := ((13290003987802280985753935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G039082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P05AtanP1 : Rat := ((908891995404437334889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G039082P05AtanP2 : Rat := ((826084659310259737483062184962117136642321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G039082P05AtanP3 : Rat := ((750821734373496774773285657201288090611262563291051151287237369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G039082P05AtanP4 : Rat := ((682415864347747899976510991383509587637789006603131820565355402798946578237888267041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G039082P05AtanP5 : Rat := ((620242316642668416029488041073732490265699248128195420536701356364166039746160896817204693360424778093449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G039082P05AtanP6 : Rat := ((563733276807625748296871428800447895740867204008024090926444944203870892955372223155197283249856119394259828797828744150042161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G039082P05AtanH6_exact : hsum (-q11EdgeS005G039082P05AtanDown ^ 2) 6 0 = q11EdgeS005G039082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge8 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (-908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082P05AtanH5_exact : hsum (-q11EdgeS005G039082P05AtanDown ^ 2) 5 1 = q11EdgeS005G039082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge8 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (-908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-908891995404437334889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH6)) = q11EdgeS005G039082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P05AtanDown ^ 2) 5 0 q11EdgeS005G039082P05AtanH6 q11EdgeS005G039082P05AtanH5 q11EdgeS005G039082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fa80eba187d6e0c1 : q11EdgeS005G039082P05AtanH4 = N3.frac (13290003987802280985753935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanH4_exact : hsum (-q11EdgeS005G039082P05AtanDown ^ 2) 4 2 = q11EdgeS005G039082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge8 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (-908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P05AtanH4 = N3.frac (13290003987802280985753935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa80eba187d6e0c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-908891995404437334889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-908891995404437334889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH5) = N3.frac (-908891995404437334889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-908891995404437334889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290003987802280985753935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH5)) = N3.frac (13290003987802280985753935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290003987802280985753935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290003987802280985753935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH5)) = q11EdgeS005G039082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P05AtanDown ^ 2) 4 1 q11EdgeS005G039082P05AtanH5 q11EdgeS005G039082P05AtanH4 q11EdgeS005G039082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6a32db6195cb0de4 : q11EdgeS005G039082P05AtanH3 = N3.frac (144604107848055543089795514658880192582203109987119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanH3_exact : hsum (-q11EdgeS005G039082P05AtanDown ^ 2) 3 3 = q11EdgeS005G039082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge8 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (-908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P05AtanH3 = N3.frac (144604107848055543089795514658880192582203109987119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a32db6195cb0de4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P05AtanH4 = N3.frac (13290003987802280985753935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa80eba187d6e0c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-908891995404437334889 : Int) * (13290003987802280985753935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12079178243406544624183397147403766247744538215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH4) = N3.frac (-12079178243406544624183397147403766247744538215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12079178243406544624183397147403766247744538215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144604107848055543089795514658880192582203109987119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH4)) = N3.frac (144604107848055543089795514658880192582203109987119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144604107848055543089795514658880192582203109987119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144604107848055543089795514658880192582203109987119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH4)) = q11EdgeS005G039082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P05AtanDown ^ 2) 3 2 q11EdgeS005G039082P05AtanH4 q11EdgeS005G039082P05AtanH3 q11EdgeS005G039082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_393de1204f84ac32 : q11EdgeS005G039082P05AtanH2 = N3.frac (1223767868310791852104116358903500322663133108418921466452934683758389030813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanH2_exact : hsum (-q11EdgeS005G039082P05AtanDown ^ 2) 2 4 = q11EdgeS005G039082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge8 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (-908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P05AtanH2 = N3.frac (1223767868310791852104116358903500322663133108418921466452934683758389030813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_393de1204f84ac32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P05AtanH3 = N3.frac (144604107848055543089795514658880192582203109987119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a32db6195cb0de4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-908891995404437334889 : Int) * (144604107848055543089795514658880192582203109987119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-131429516125697659421761822268441761062646423176494305067682747479294791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH3) = N3.frac (-131429516125697659421761822268441761062646423176494305067682747479294791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-131429516125697659421761822268441761062646423176494305067682747479294791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223767868310791852104116358903500322663133108418921466452934683758389030813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH3)) = N3.frac (1223767868310791852104116358903500322663133108418921466452934683758389030813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223767868310791852104116358903500322663133108418921466452934683758389030813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223767868310791852104116358903500322663133108418921466452934683758389030813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH3)) = q11EdgeS005G039082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P05AtanDown ^ 2) 2 3 q11EdgeS005G039082P05AtanH3 q11EdgeS005G039082P05AtanH2 q11EdgeS005G039082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8c69c8973b1a96e7 : q11EdgeS005G039082P05AtanH1 = N3.frac (2465952753668910314864579005985654548878234006281241295340136716769905910448786056340968148990810523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanH1_exact : hsum (-q11EdgeS005G039082P05AtanDown ^ 2) 1 5 = q11EdgeS005G039082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge8 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (-908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P05AtanH1 = N3.frac (2465952753668910314864579005985654548878234006281241295340136716769905910448786056340968148990810523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c69c8973b1a96e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P05AtanH2 = N3.frac (1223767868310791852104116358903500322663133108418921466452934683758389030813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_393de1204f84ac32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-908891995404437334889 : Int) * (1223767868310791852104116358903500322663133108418921466452934683758389030813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1112272819740830301671064640178143487889717040692653948696340264757872827853778935553061420934757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH2) = N3.frac (-1112272819740830301671064640178143487889717040692653948696340264757872827853778935553061420934757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1112272819740830301671064640178143487889717040692653948696340264757872827853778935553061420934757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465952753668910314864579005985654548878234006281241295340136716769905910448786056340968148990810523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH2)) = N3.frac (2465952753668910314864579005985654548878234006281241295340136716769905910448786056340968148990810523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465952753668910314864579005985654548878234006281241295340136716769905910448786056340968148990810523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465952753668910314864579005985654548878234006281241295340136716769905910448786056340968148990810523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH2)) = q11EdgeS005G039082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P05AtanDown ^ 2) 1 4 q11EdgeS005G039082P05AtanH2 q11EdgeS005G039082P05AtanH1 q11EdgeS005G039082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2239a82fc4e9c6e7 : q11EdgeS005G039082P05AtanH0 = N3.frac (8945254542852283060332550540818410133873991990130899139480155314833984165520961335508584028043957985155244148617695968310893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanH0_exact : hsum (-q11EdgeS005G039082P05AtanDown ^ 2) 0 6 = q11EdgeS005G039082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge8 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (-908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P05AtanH0 = N3.frac (8945254542852283060332550540818410133873991990130899139480155314833984165520961335508584028043957985155244148617695968310893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2239a82fc4e9c6e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P05AtanH1 = N3.frac (2465952753668910314864579005985654548878234006281241295340136716769905910448786056340968148990810523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c69c8973b1a96e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-908891995404437334889 : Int) * (2465952753668910314864579005985654548878234006281241295340136716769905910448786056340968148990810523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2241284718855202825209390172026010678438582022360332478079355579359844767393403883137121071719600770160342267874096236947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH1) = N3.frac (-2241284718855202825209390172026010678438582022360332478079355579359844767393403883137121071719600770160342267874096236947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2241284718855202825209390172026010678438582022360332478079355579359844767393403883137121071719600770160342267874096236947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945254542852283060332550540818410133873991990130899139480155314833984165520961335508584028043957985155244148617695968310893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH1)) = N3.frac (8945254542852283060332550540818410133873991990130899139480155314833984165520961335508584028043957985155244148617695968310893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945254542852283060332550540818410133873991990130899139480155314833984165520961335508584028043957985155244148617695968310893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945254542852283060332550540818410133873991990130899139480155314833984165520961335508584028043957985155244148617695968310893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P05AtanDown ^ 2)) * q11EdgeS005G039082P05AtanH1)) = q11EdgeS005G039082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P05AtanDown ^ 2) 0 5 q11EdgeS005G039082P05AtanH1 q11EdgeS005G039082P05AtanH0 q11EdgeS005G039082P05AtanH1_exact hBridge33
theorem q11EdgeS005G039082P05AtanP0_exact : (q11EdgeS005G039082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G039082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_217287bc62ca17be : q11EdgeS005G039082P05AtanP1 = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanP1_exact : (q11EdgeS005G039082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G039082P05AtanP1 = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_217287bc62ca17be
  have hBridge2 : q11EdgeS005G039082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge10 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (908891995404437334889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P05AtanP0 * (q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (908891995404437334889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (908891995404437334889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P05AtanP0 * (q11EdgeS005G039082P05AtanDown ^ 2)) = q11EdgeS005G039082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05AtanDown ^ 2) 0 q11EdgeS005G039082P05AtanP0 q11EdgeS005G039082P05AtanP1 q11EdgeS005G039082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7353c4034fae7e8b : q11EdgeS005G039082P05AtanP2 = N3.frac (826084659310259737483062184962117136642321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanP2_exact : (q11EdgeS005G039082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G039082P05AtanP2 = N3.frac (826084659310259737483062184962117136642321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7353c4034fae7e8b
  have hBridge2 : q11EdgeS005G039082P05AtanP1 = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_217287bc62ca17be
  have hBridge3 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge10 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (908891995404437334889 : Int) * (908891995404437334889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (826084659310259737483062184962117136642321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P05AtanP1 * (q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (826084659310259737483062184962117136642321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (826084659310259737483062184962117136642321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (826084659310259737483062184962117136642321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P05AtanP1 * (q11EdgeS005G039082P05AtanDown ^ 2)) = q11EdgeS005G039082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05AtanDown ^ 2) 1 q11EdgeS005G039082P05AtanP1 q11EdgeS005G039082P05AtanP2 q11EdgeS005G039082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b3622a1cd5816265 : q11EdgeS005G039082P05AtanP3 = N3.frac (750821734373496774773285657201288090611262563291051151287237369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanP3_exact : (q11EdgeS005G039082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G039082P05AtanP3 = N3.frac (750821734373496774773285657201288090611262563291051151287237369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b3622a1cd5816265
  have hBridge2 : q11EdgeS005G039082P05AtanP2 = N3.frac (826084659310259737483062184962117136642321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7353c4034fae7e8b
  have hBridge3 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge10 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (826084659310259737483062184962117136642321 : Int) * (908891995404437334889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (750821734373496774773285657201288090611262563291051151287237369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P05AtanP2 * (q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (750821734373496774773285657201288090611262563291051151287237369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (750821734373496774773285657201288090611262563291051151287237369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (750821734373496774773285657201288090611262563291051151287237369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P05AtanP2 * (q11EdgeS005G039082P05AtanDown ^ 2)) = q11EdgeS005G039082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05AtanDown ^ 2) 2 q11EdgeS005G039082P05AtanP2 q11EdgeS005G039082P05AtanP3 q11EdgeS005G039082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1cd953ab3b1dede9 : q11EdgeS005G039082P05AtanP4 = N3.frac (682415864347747899976510991383509587637789006603131820565355402798946578237888267041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanP4_exact : (q11EdgeS005G039082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G039082P05AtanP4 = N3.frac (682415864347747899976510991383509587637789006603131820565355402798946578237888267041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1cd953ab3b1dede9
  have hBridge2 : q11EdgeS005G039082P05AtanP3 = N3.frac (750821734373496774773285657201288090611262563291051151287237369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b3622a1cd5816265
  have hBridge3 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge10 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (750821734373496774773285657201288090611262563291051151287237369 : Int) * (908891995404437334889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (682415864347747899976510991383509587637789006603131820565355402798946578237888267041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P05AtanP3 * (q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (682415864347747899976510991383509587637789006603131820565355402798946578237888267041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (682415864347747899976510991383509587637789006603131820565355402798946578237888267041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (682415864347747899976510991383509587637789006603131820565355402798946578237888267041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P05AtanP3 * (q11EdgeS005G039082P05AtanDown ^ 2)) = q11EdgeS005G039082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05AtanDown ^ 2) 3 q11EdgeS005G039082P05AtanP3 q11EdgeS005G039082P05AtanP4 q11EdgeS005G039082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d6aedfa954b24b61 : q11EdgeS005G039082P05AtanP5 = N3.frac (620242316642668416029488041073732490265699248128195420536701356364166039746160896817204693360424778093449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanP5_exact : (q11EdgeS005G039082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G039082P05AtanP5 = N3.frac (620242316642668416029488041073732490265699248128195420536701356364166039746160896817204693360424778093449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6aedfa954b24b61
  have hBridge2 : q11EdgeS005G039082P05AtanP4 = N3.frac (682415864347747899976510991383509587637789006603131820565355402798946578237888267041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1cd953ab3b1dede9
  have hBridge3 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge10 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (682415864347747899976510991383509587637789006603131820565355402798946578237888267041 : Int) * (908891995404437334889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (620242316642668416029488041073732490265699248128195420536701356364166039746160896817204693360424778093449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P05AtanP4 * (q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (620242316642668416029488041073732490265699248128195420536701356364166039746160896817204693360424778093449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (620242316642668416029488041073732490265699248128195420536701356364166039746160896817204693360424778093449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (620242316642668416029488041073732490265699248128195420536701356364166039746160896817204693360424778093449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P05AtanP4 * (q11EdgeS005G039082P05AtanDown ^ 2)) = q11EdgeS005G039082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05AtanDown ^ 2) 4 q11EdgeS005G039082P05AtanP4 q11EdgeS005G039082P05AtanP5 q11EdgeS005G039082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_feb6763d5b68a04b : q11EdgeS005G039082P05AtanP6 = N3.frac (563733276807625748296871428800447895740867204008024090926444944203870892955372223155197283249856119394259828797828744150042161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanP6_exact : (q11EdgeS005G039082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G039082P05AtanP6 = N3.frac (563733276807625748296871428800447895740867204008024090926444944203870892955372223155197283249856119394259828797828744150042161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_feb6763d5b68a04b
  have hBridge2 : q11EdgeS005G039082P05AtanP5 = N3.frac (620242316642668416029488041073732490265699248128195420536701356364166039746160896817204693360424778093449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6aedfa954b24b61
  have hBridge3 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30147835667 : Int) * (30147835667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (908891995404437334889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P05AtanDown ^ 2) = (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanDown) := pow_two q11EdgeS005G039082P05AtanDown
  have hBridge10 : (q11EdgeS005G039082P05AtanDown ^ 2) = N3.frac (908891995404437334889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (620242316642668416029488041073732490265699248128195420536701356364166039746160896817204693360424778093449 : Int) * (908891995404437334889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (563733276807625748296871428800447895740867204008024090926444944203870892955372223155197283249856119394259828797828744150042161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P05AtanP5 * (q11EdgeS005G039082P05AtanDown ^ 2)) = N3.frac (563733276807625748296871428800447895740867204008024090926444944203870892955372223155197283249856119394259828797828744150042161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (563733276807625748296871428800447895740867204008024090926444944203870892955372223155197283249856119394259828797828744150042161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (563733276807625748296871428800447895740867204008024090926444944203870892955372223155197283249856119394259828797828744150042161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P05AtanP5 * (q11EdgeS005G039082P05AtanDown ^ 2)) = q11EdgeS005G039082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P05AtanDown ^ 2) 5 q11EdgeS005G039082P05AtanP5 q11EdgeS005G039082P05AtanP6 q11EdgeS005G039082P05AtanP5_exact hBridge19
def q11EdgeS005G039082P05AtanSeries : QI := ⟨((4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773 : Rat) / (45045 * 2 ^ 520)), ((4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G039082P05AtanShifted : QI := ⟨((4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773 : Rat) / (45045 * 2 ^ 520)), ((4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G039082P05AtanPositive : QI := ⟨((4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G039082P05AtanValue : QI := ⟨((-1696968542333 : Rat) / 1099511627776), ((-1696968542331 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f1f157a58570c9ef : q11EdgeS005G039082P05AtanSeries.lo = N3.frac (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cde794c183c610dc : q11EdgeS005G039082P05AtanSeries.hi = N3.frac (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanSeries_exact : atser q11EdgeS005G039082P05AtanRatio = q11EdgeS005G039082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082P05AtanRatio q11EdgeS005G039082P05AtanDown q11EdgeS005G039082P05AtanUp q11EdgeS005G039082P05AtanH0 q11EdgeS005G039082P05AtanP6 q11EdgeS005G039082P05AtanSeries
    q11EdgeS005G039082P05AtanDown_exact q11EdgeS005G039082P05AtanUp_exact q11EdgeS005G039082P05AtanH0_exact q11EdgeS005G039082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P05AtanDown = N3.frac (30147835667) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P05AtanUp = N3.frac (7536958917) (274877906944) := by simp only [q11EdgeS005G039082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P05AtanH0 = N3.frac (8945254542852283060332550540818410133873991990130899139480155314833984165520961335508584028043957985155244148617695968310893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2239a82fc4e9c6e7
  have hBridge7 : q11EdgeS005G039082P05AtanP6 = N3.frac (563733276807625748296871428800447895740867204008024090926444944203870892955372223155197283249856119394259828797828744150042161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_feb6763d5b68a04b
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30147835667 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (30147835667 : Int) * (8945254542852283060332550540818410133873991990130899139480155314833984165520961335508584028043957985155244148617695968310893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (269680063957395839158673580075565404404240580603740633075999434239251602009006069786773643145330164788712726075789623260805241730020631 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanH0) = N3.frac (269680063957395839158673580075565404404240580603740633075999434239251602009006069786773643145330164788712726075789623260805241730020631) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30147835667 : Int) * (563733276807625748296871428800447895740867204008024090926444944203870892955372223155197283249856119394259828797828744150042161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16995338189215723432091984965703394096791613682503674042627527962381283826103109748499339932381513988892476901696495145044458660949556387 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanP6) = N3.frac (16995338189215723432091984965703394096791613682503674042627527962381283826103109748499339932381513988892476901696495145044458660949556387) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (16995338189215723432091984965703394096791613682503674042627527962381283826103109748499339932381513988892476901696495145044458660949556387 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16995338189215723432091984965703394096791613682503674042627527962381283826103109748499339932381513988892476901696495145044458660949556387 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanP6) / (13 : Rat)) = N3.frac (16995338189215723432091984965703394096791613682503674042627527962381283826103109748499339932381513988892476901696495145044458660949556387) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((269680063957395839158673580075565404404240580603740633075999434239251602009006069786773643145330164788712726075789623260805241730020631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16995338189215723432091984965703394096791613682503674042627527962381283826103109748499339932381513988892476901696495145044458660949556387 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanH0) - ((q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanP6) / (13 : Rat))) = N3.frac (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((269680063957395839158673580075565404404240580603740633075999434239251602009006069786773643145330164788712726075789623260805241730020631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16995338189215723432091984965703394096791613682503674042627527962381283826103109748499339932381513988892476901696495145044458660949556387 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4238301500594464954449039861088362031414594740918685558776382107325940572655302183123983860195971186421029808836529892225130852111971971356811385899752173402683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanH0) + ((q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanP6) / (13 : Rat))) = N3.frac (4238301500594464954449039861088362031414594740918685558776382107325940572655302183123983860195971186421029808836529892225130852111971971356811385899752173402683) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((7536958917 : Int) * 1099511627776 - (30147835667 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P05AtanUp - q11EdgeS005G039082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4238301500594464954449039861088362031414594740918685558776382107325940572655302183123983860195971186421029808836529892225130852111971971356811385899752173402683 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanH0) + ((q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P05AtanUp - q11EdgeS005G039082P05AtanDown)) = N3.frac (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082P05AtanSeries.lo = N3.frac (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1f157a58570c9ef
  have hBridge52 : q11EdgeS005G039082P05AtanSeries.hi = N3.frac (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cde794c183c610dc
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanH0) - ((q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanP6) / (13 : Rat))) = q11EdgeS005G039082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanH0) + ((q11EdgeS005G039082P05AtanDown * q11EdgeS005G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P05AtanUp - q11EdgeS005G039082P05AtanDown)) = q11EdgeS005G039082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7f9aa84de1a4ef9a : q11EdgeS005G039082P05AtanShifted.lo = N3.frac (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ef01af2437c261b : q11EdgeS005G039082P05AtanShifted.hi = N3.frac (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanShifted_exact : atanS q11EdgeS005G039082P05AtanReduced = q11EdgeS005G039082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082P05AtanReduced q11EdgeS005G039082P05AtanRatio q11EdgeS005G039082P05AtanIndex q11EdgeS005G039082P05AtanSeries q11EdgeS005G039082P05AtanShifted
    q11EdgeS005G039082P05AtanIndex_exact q11EdgeS005G039082P05AtanRatio_exact q11EdgeS005G039082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P05AtanSeries.lo = N3.frac (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1f157a58570c9ef
  have hBridge5 : q11EdgeS005G039082P05AtanSeries.hi = N3.frac (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cde794c183c610dc
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082P05AtanSeries.lo) = N3.frac (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082P05AtanSeries.hi) = N3.frac (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082P05AtanShifted.lo = N3.frac (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f9aa84de1a4ef9a
  have hBridge17 : q11EdgeS005G039082P05AtanShifted.hi = N3.frac (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ef01af2437c261b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082P05AtanSeries.lo) = q11EdgeS005G039082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082P05AtanSeries.hi) = q11EdgeS005G039082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_33662fde572e0acb : q11EdgeS005G039082P05AtanPositive.lo = N3.frac (4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_def3f941f8e4aea2 : q11EdgeS005G039082P05AtanPositive.hi = N3.frac (4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P05AtanPositive_exact : atanP q11EdgeS005G039082P05AtanMagnitude = q11EdgeS005G039082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082P05AtanMagnitude q11EdgeS005G039082P05AtanReduced q11EdgeS005G039082P05AtanShifted q11EdgeS005G039082P05AtanPositive
    q11EdgeS005G039082P05AtanReduced_exact q11EdgeS005G039082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P05AtanMagnitude = N3.frac (17013257247960948175501987) (466491550185075000000000) := by simp only [q11EdgeS005G039082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (466491550185075000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 466491550185075000000000 < (17013257247960948175501987 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082P05AtanShifted.lo = N3.frac (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f9aa84de1a4ef9a
  have hBridge24 : q11EdgeS005G039082P05AtanShifted.hi = N3.frac (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ef01af2437c261b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4238301500735084117898023731150946078630627917161131162112725732816391297901627053099120202554290374833524804677424296337494613440297425421284926711374014380603 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P05AtanShifted.hi) = N3.frac (4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4238301500594464954331262167437097068030197285106361037685616224506190111539893414344681563281076635863929383105126000282105987183215260001653287379371747640773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P05AtanShifted.lo) = N3.frac (4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082P05AtanPositive.lo = N3.frac (4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33662fde572e0acb
  have hBridge46 : q11EdgeS005G039082P05AtanPositive.hi = N3.frac (4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_def3f941f8e4aea2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P05AtanShifted.hi) = q11EdgeS005G039082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P05AtanShifted.lo) = q11EdgeS005G039082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082P05AtanValue_exact : atanI q11EdgeS005G039082P05AtanArgument = q11EdgeS005G039082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082P05AtanArgument q11EdgeS005G039082P05AtanMagnitude q11EdgeS005G039082P05AtanPositive q11EdgeS005G039082P05AtanValue
    q11EdgeS005G039082P05AtanMagnitude_exact q11EdgeS005G039082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P05AtanArgument = N3.frac (-17013257247960948175501987) (466491550185075000000000) := by simp only [q11EdgeS005G039082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (466491550185075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-17013257247960948175501987 : Int) * 1 < (0 : Int) * 466491550185075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G039082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P05AtanPositive.lo = N3.frac (4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33662fde572e0acb
  have hBridge10 : q11EdgeS005G039082P05AtanPositive.hi = N3.frac (4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_def3f941f8e4aea2
  have hBridge11 : (-q11EdgeS005G039082P05AtanPositive.hi) = N3.frac (-4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-1696968542333 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1689370341034902612370503079935192702904866510368385835083750127090984118808014554290815547449085067378560919892796964918871086282711642828478531235764246854121546781898571776 rfl
  have hInt14 : (-4551435409966039187142851932113461336941348484833622562019949540480839918509279590660287214672333959599126029193956568031945798720977750680161372386107020942927530759648905999 : Int) * 1099511627776 < ((-1696968542333 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1259627257618731598324379517936791373327106308911811233761747066426822818372956752203522478727321987798672893837721903053332740139476507773265139269504591545878453218101428223 rfl
  have hBridge15 : (rdn (-q11EdgeS005G039082P05AtanPositive.hi)) = N3.frac (-1696968542333) 1099511627776 := root129_rdn_cert (-1696968542333 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G039082P05AtanPositive.lo) = N3.frac (-4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1696968542331 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (-4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1689370359717165620347741769946408201719350677536644897468590096423884202902546165795238601830022804057193360679236773828546931267630116668186296069486135359887251250262048767 rfl
  have hInt19 : (-4551435409963357089434343944324015320684466199986528531294339498079572119765513422923242486946092232129886848264652705515012941071677074266714239527723453947475155485735843057 : Int) * 1099511627776 ≤ (-1696968542331 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1259627238936468590347140827925575874512622141743552171376907097093922734278425140699099424346384251120040453051282094143656895154558033933557374435782703040112748749737951232 rfl
  have hBridge20 : (rup (-q11EdgeS005G039082P05AtanPositive.lo)) = N3.frac (-1696968542331) 1099511627776 := root129_rup_cert (-1696968542331 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P05AtanValue.lo = N3.frac (-1696968542333) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G039082P05AtanValue.hi = N3.frac (-1696968542331) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1696968542333 : Int) * 1099511627776 = (-1696968542333 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G039082P05AtanPositive.hi)) = q11EdgeS005G039082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1696968542331 : Int) * 1099511627776 = (-1696968542331 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G039082P05AtanPositive.lo)) = q11EdgeS005G039082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G039082P05 : EV := ⟨⟨((525534065513 : Rat) / 549755813888), ((1051068131029 : Rat) / 1099511627776)⟩, ⟨((54729018365 : Rat) / 2199023255552), ((54729018367 : Rat) / 2199023255552)⟩, ⟨((-1696968542333 : Rat) / 1099511627776), ((-1696968542331 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G039082P05AtU_exact : edge q11EdgeS005G039082P05U q11EdgeS005G039082Y = q11EdgeS005G039082P05 := by
  refine q11Edge082_exact q11EdgeS005G039082P05U q11EdgeS005G039082Y q11EdgeS005G039082P05LogArgument q11EdgeS005G039082P05AtanArgument q11EdgeS005G039082P05LogValue q11EdgeS005G039082P05AtanValue q11EdgeS005G039082P05
    q11EdgeS005G039082P05LogArgument_exact q11EdgeS005G039082P05AtanArgument_exact q11EdgeS005G039082P05LogValue_exact q11EdgeS005G039082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P05U = N3.frac (-17013257247960948175501987) (16601296086579153507122500) := by simp only [q11EdgeS005G039082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (16601296086579153507122500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-17013257247960948175501987 : Int) * 1 < (0 : Int) * 16601296086579153507122500 := by decide +kernel
  have hBridge19 : q11EdgeS005G039082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082P05LogValue.lo = N3.frac (54729018365) (1099511627776) := by simp only [q11EdgeS005G039082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082P05LogValue.hi = N3.frac (54729018367) (1099511627776) := by simp only [q11EdgeS005G039082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (54729018365 : Int) * (2199023255552 : Int) = (54729018365 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.lo) = N3.frac (54729018365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (54729018367 : Int) * (2199023255552 : Int) = (54729018367 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.hi) = N3.frac (54729018367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082P05AtanValue.lo = N3.frac (-1696968542333) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082P05AtanValue.hi = N3.frac (-1696968542331) (1099511627776) := by simp only [q11EdgeS005G039082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((54729018367 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2144294237185 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2144294237185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (7301327233338393480033775673933824000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-17013257247960948175501987 : Int) * (-2144294237185 : Int) * (7301327233338393480033775673933824000 : Int) = (7296285894509718752931470143723357319 : Int) * 16601296086579153507122500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.hi) - (1 : Rat))) = N3.frac (7296285894509718752931470143723357319) (7301327233338393480033775673933824000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (-1696968542333 : Int) * (57041619010456199062763872452608 : Int) = (-2473817143525713247257124921875 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082P05AtanValue.lo) = N3.frac (-2473817143525713247257124921875) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7301327233338393480033775673933824000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7301327233338393480033775673933824000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((7296285894509718752931470143723357319 : Int) * 57041619010456199062763872452608 + (-2473817143525713247257124921875 : Int) * 7301327233338393480033775673933824000) * (7301327233338393480033775673933824000 : Int) = (6979637300138427457282558153723357319 : Int) * 7301327233338393480033775673933824000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P05AtanValue.lo)) = N3.frac (6979637300138427457282558153723357319) (7301327233338393480033775673933824000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((54729018365 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2144294237187 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2144294237187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-17013257247960948175501987 : Int) * (-2144294237187 : Int) * (36506636166691967400168878369669120000 : Int) = (36481429472582620279153272614967790569 : Int) * 16601296086579153507122500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.lo) - (1 : Rat))) = N3.frac (36481429472582620279153272614967790569) (36506636166691967400168878369669120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (-1696968542331 : Int) * (57041619010456199062763872452608 : Int) = (-2473817143522797675068468203125 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082P05AtanValue.hi) = N3.frac (-2473817143522797675068468203125) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((36481429472582620279153272614967790569 : Int) * 57041619010456199062763872452608 + (-2473817143522797675068468203125 : Int) * 36506636166691967400168878369669120000) * (36506636166691967400168878369669120000 : Int) = (34898186500728029767109452964967790569 : Int) * 36506636166691967400168878369669120000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P05AtanValue.hi)) = N3.frac (34898186500728029767109452964967790569) (36506636166691967400168878369669120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7301327233338393480033775673933824000 : Nat) := by decide +kernel
  have hInt79 : (1051068131026 : Int) * 7301327233338393480033775673933824000 ≤ (6979637300138427457282558153723357319 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (6979637300138427457282558153723357319 : Int) * 1099511627776 < ((1051068131026 : Int)+1) * 7301327233338393480033775673933824000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P05AtanValue.lo))) = N3.frac (1051068131026) 1099511627776 := root129_rdn_cert (1051068131026 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (36506636166691967400168878369669120000 : Nat) := by decide +kernel
  have hInt83 : ((1051068131029 : Int)-1) * 36506636166691967400168878369669120000 < (34898186500728029767109452964967790569 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (34898186500728029767109452964967790569 : Int) * 1099511627776 ≤ (1051068131029 : Int) * 36506636166691967400168878369669120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P05AtanValue.hi))) = N3.frac (1051068131029) 1099511627776 := root129_rup_cert (1051068131029 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082P05.g.lo = N3.frac (525534065513) (549755813888) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1051068131026 : Int) * 549755813888 = (525534065513 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P05AtanValue.lo))) = q11EdgeS005G039082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082P05.g.hi = N3.frac (1051068131029) (1099511627776) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1051068131029 : Int) * 1099511627776 = (1051068131029 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P05AtanValue.hi))) = q11EdgeS005G039082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082P05.l.lo = N3.frac (54729018365) (2199023255552) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (54729018365 : Int) * 2199023255552 = (54729018365 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.lo) = q11EdgeS005G039082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082P05.l.hi = N3.frac (54729018367) (2199023255552) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (54729018367 : Int) * 2199023255552 = (54729018367 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P05LogValue.hi) = q11EdgeS005G039082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082P05.a.lo = N3.frac (-1696968542333) (1099511627776) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1696968542333 : Int) * 1099511627776 = (-1696968542333 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082P05AtanValue.lo = q11EdgeS005G039082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082P05.a.hi = N3.frac (-1696968542331) (1099511627776) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1696968542331 : Int) * 1099511627776 = (-1696968542331 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082P05AtanValue.hi = q11EdgeS005G039082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082P05_exact : edge (q11EdgeS005G039082X - pinnedEdge 5) q11EdgeS005G039082Y = q11EdgeS005G039082P05 := by
  rw [q11EdgeS005G039082P05U_exact]
  exact q11EdgeS005G039082P05AtU_exact

end Li2Lean.P0.Q11Data
end
