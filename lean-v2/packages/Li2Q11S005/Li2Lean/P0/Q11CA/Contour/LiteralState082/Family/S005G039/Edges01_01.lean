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

def q11EdgeS005G039082P01U : Rat := ((-8712609204671371421940737 : Rat) / 16601296086579153507122500)
def q11EdgeS005G039082P01LogArgument : Rat := ((76127173519718381623924357799310423114839540103169 : Rat) / 275603031754268317098307283529882291658230006250000)
def q11EdgeS005G039082P01AtanArgument : Rat := ((-8712609204671371421940737 : Rat) / 466491550185075000000000)
theorem q11EdgeS005G039082P01U_exact : q11EdgeS005G039082X - pinnedEdge 1 = q11EdgeS005G039082P01U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 32 - (12 : Int) * 33202592173158307014245000) * (16601296086579153507122500 : Int) = (-8712609204671371421940737 : Int) * 33202592173158307014245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X - pinnedEdge 1) = N3.frac (-8712609204671371421940737) (16601296086579153507122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082P01U = N3.frac (-8712609204671371421940737) (16601296086579153507122500) := by simp only [q11EdgeS005G039082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-8712609204671371421940737 : Int) * 16601296086579153507122500 = (-8712609204671371421940737 : Int) * 16601296086579153507122500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X - pinnedEdge 1) = q11EdgeS005G039082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082P01LogArgument_exact : q11EdgeS005G039082P01U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082P01LogArgument := by
  have hBridge1 : q11EdgeS005G039082P01U = N3.frac (-8712609204671371421940737) (16601296086579153507122500) := by simp only [q11EdgeS005G039082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-8712609204671371421940737 : Int) * (-8712609204671371421940737 : Int) * (275603031754268317098307283529882291658230006250000 : Int) = (75909559153324307276657605043685423114839540103169 : Int) * 16601296086579153507122500 * 16601296086579153507122500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P01U * q11EdgeS005G039082P01U) = N3.frac (75909559153324307276657605043685423114839540103169) (275603031754268317098307283529882291658230006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01U ^ 2) = (q11EdgeS005G039082P01U * q11EdgeS005G039082P01U) := pow_two q11EdgeS005G039082P01U
  have hBridge8 : (q11EdgeS005G039082P01U ^ 2) = N3.frac (75909559153324307276657605043685423114839540103169) (275603031754268317098307283529882291658230006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((75909559153324307276657605043685423114839540103169 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 275603031754268317098307283529882291658230006250000) * (275603031754268317098307283529882291658230006250000 : Int) = (76127173519718381623924357799310423114839540103169 : Int) * 275603031754268317098307283529882291658230006250000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082P01U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (76127173519718381623924357799310423114839540103169) (275603031754268317098307283529882291658230006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082P01LogArgument = N3.frac (76127173519718381623924357799310423114839540103169) (275603031754268317098307283529882291658230006250000) := by simp only [q11EdgeS005G039082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76127173519718381623924357799310423114839540103169 : Int) * 275603031754268317098307283529882291658230006250000 = (76127173519718381623924357799310423114839540103169 : Int) * 275603031754268317098307283529882291658230006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082P01U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082P01AtanArgument_exact : q11EdgeS005G039082P01U / q11EdgeS005G039082Y = q11EdgeS005G039082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G039082P01U = N3.frac (-8712609204671371421940737) (16601296086579153507122500) := by simp only [q11EdgeS005G039082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-8712609204671371421940737 : Int) * 6640518434631661402849 * (466491550185075000000000 : Int) = (-8712609204671371421940737 : Int) * 16601296086579153507122500 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P01U / q11EdgeS005G039082Y) = N3.frac (-8712609204671371421940737) (466491550185075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082P01AtanArgument = N3.frac (-8712609204671371421940737) (466491550185075000000000) := by simp only [q11EdgeS005G039082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-8712609204671371421940737 : Int) * 466491550185075000000000 = (-8712609204671371421940737 : Int) * 466491550185075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P01U / q11EdgeS005G039082Y) = q11EdgeS005G039082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082P01LogK : Int := -2
def q11EdgeS005G039082P01LogDown : Rat := ((303707517083 : Rat) / 274877906944)
def q11EdgeS005G039082P01LogUp : Rat := ((1214830068333 : Rat) / 1099511627776)
def q11EdgeS005G039082P01LogY : Rat := ((28829610139 : Rat) / 578585424027)
theorem q11EdgeS005G039082P01LogK_exact : logRed q11EdgeS005G039082P01LogArgument = q11EdgeS005G039082P01LogK := by
  have hBridge1 : q11EdgeS005G039082P01LogArgument = N3.frac (76127173519718381623924357799310423114839540103169) (275603031754268317098307283529882291658230006250000) := by simp only [q11EdgeS005G039082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (275603031754268317098307283529882291658230006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-92973757698978584722666364051853677479428822575071 : Int) * 76127173519718381623924357799310423114839540103169 + (25681246465536313258973845268764827180514565325374 : Int) * 275603031754268317098307283529882291658230006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082P01LogArgument.num = (76127173519718381623924357799310423114839540103169 : Int) ∧ q11EdgeS005G039082P01LogArgument.den = (275603031754268317098307283529882291658230006250000 : Nat) := N3.canonical hInt2 (-92973757698978584722666364051853677479428822575071) (25681246465536313258973845268764827180514565325374) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 165 ≤ 76127173519718381623924357799310423114839540103169 := by decide +kernel
  have hInt6 : (76127173519718381623924357799310423114839540103169 : Nat) < 2 ^ (165 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 76127173519718381623924357799310423114839540103169 = 165 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 167 ≤ 275603031754268317098307283529882291658230006250000 := by decide +kernel
  have hInt9 : (275603031754268317098307283529882291658230006250000 : Nat) < 2 ^ (167 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 275603031754268317098307283529882291658230006250000 = 167 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68900757938567079274576820882470572914557501562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76127173519718381623924357799310423114839540103169 : Int) * 4 * (68900757938567079274576820882470572914557501562500 : Int) = (76127173519718381623924357799310423114839540103169 : Int) * 275603031754268317098307283529882291658230006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082P01LogArgument / pow2z (-2 : Int)) = N3.frac (76127173519718381623924357799310423114839540103169) (68900757938567079274576820882470572914557501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (68900757938567079274576820882470572914557501562500 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (76127173519718381623924357799310423114839540103169 : Int) * 3 ≤ (4 : Int) * 68900757938567079274576820882470572914557501562500 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P01LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (68900757938567079274576820882470572914557501562500 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 68900757938567079274576820882470572914557501562500 ≤ (76127173519718381623924357799310423114839540103169 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082P01LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (165 : Int) - 167 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082P01LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 76127173519718381623924357799310423114839540103169 : Int) - (Nat.log2 275603031754268317098307283529882291658230006250000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G039082P01LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G039082P01LogDown_exact : rdn (q11EdgeS005G039082P01LogArgument / pow2z q11EdgeS005G039082P01LogK) = q11EdgeS005G039082P01LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G039082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G039082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G039082P01LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G039082P01LogArgument = N3.frac (76127173519718381623924357799310423114839540103169) (275603031754268317098307283529882291658230006250000) := by simp only [q11EdgeS005G039082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68900757938567079274576820882470572914557501562500 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (76127173519718381623924357799310423114839540103169 : Int) * 4 * (68900757938567079274576820882470572914557501562500 : Int) = (76127173519718381623924357799310423114839540103169 : Int) * 275603031754268317098307283529882291658230006250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P01LogArgument / pow2z q11EdgeS005G039082P01LogK) = N3.frac (76127173519718381623924357799310423114839540103169) (68900757938567079274576820882470572914557501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (68900757938567079274576820882470572914557501562500 : Nat) := by decide +kernel
  have hInt18 : (1214830068332 : Int) * 68900757938567079274576820882470572914557501562500 ≤ (76127173519718381623924357799310423114839540103169 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (76127173519718381623924357799310423114839540103169 : Int) * 1099511627776 < ((1214830068332 : Int)+1) * 68900757938567079274576820882470572914557501562500 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G039082P01LogArgument / pow2z q11EdgeS005G039082P01LogK)) = N3.frac (1214830068332) 1099511627776 := root129_rdn_cert (1214830068332 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P01LogDown = N3.frac (303707517083) (274877906944) := by simp only [q11EdgeS005G039082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1214830068332 : Int) * 274877906944 = (303707517083 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G039082P01LogArgument / pow2z q11EdgeS005G039082P01LogK)) = q11EdgeS005G039082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G039082P01LogUp_exact : rup (q11EdgeS005G039082P01LogArgument / pow2z q11EdgeS005G039082P01LogK) = q11EdgeS005G039082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G039082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G039082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G039082P01LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G039082P01LogArgument = N3.frac (76127173519718381623924357799310423114839540103169) (275603031754268317098307283529882291658230006250000) := by simp only [q11EdgeS005G039082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (275603031754268317098307283529882291658230006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68900757938567079274576820882470572914557501562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76127173519718381623924357799310423114839540103169 : Int) * 4 * (68900757938567079274576820882470572914557501562500 : Int) = (76127173519718381623924357799310423114839540103169 : Int) * 275603031754268317098307283529882291658230006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082P01LogArgument / pow2z q11EdgeS005G039082P01LogK) = N3.frac (76127173519718381623924357799310423114839540103169) (68900757938567079274576820882470572914557501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (68900757938567079274576820882470572914557501562500 : Nat) := by decide +kernel
  have hInt25 : ((1214830068333 : Int)-1) * 68900757938567079274576820882470572914557501562500 < (76127173519718381623924357799310423114839540103169 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (76127173519718381623924357799310423114839540103169 : Int) * 1099511627776 ≤ (1214830068333 : Int) * 68900757938567079274576820882470572914557501562500 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G039082P01LogArgument / pow2z q11EdgeS005G039082P01LogK)) = N3.frac (1214830068333) 1099511627776 := root129_rup_cert (1214830068333 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G039082P01LogUp = N3.frac (1214830068333) (1099511627776) := by simp only [q11EdgeS005G039082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1214830068333 : Int) * 1099511627776 = (1214830068333 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G039082P01LogArgument / pow2z q11EdgeS005G039082P01LogK)) = q11EdgeS005G039082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G039082P01LogY_exact : logCoordinate q11EdgeS005G039082P01LogDown = q11EdgeS005G039082P01LogY := by
  have hBridge1 : q11EdgeS005G039082P01LogDown = N3.frac (303707517083) (274877906944) := by simp only [q11EdgeS005G039082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((303707517083 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (28829610139 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082P01LogDown - (1 : Rat)) = N3.frac (28829610139) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((303707517083 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (578585424027 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P01LogDown + (1 : Rat)) = N3.frac (578585424027) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28829610139 : Int) * 274877906944 * (578585424027 : Int) = (28829610139 : Int) * 274877906944 * (578585424027 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082P01LogDown - (1 : Rat)) / (q11EdgeS005G039082P01LogDown + (1 : Rat))) = N3.frac (28829610139) (578585424027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082P01LogDown = ((q11EdgeS005G039082P01LogDown - (1 : Rat)) / (q11EdgeS005G039082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082P01LogDown = N3.frac (28829610139) (578585424027) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28829610139 : Int) * 578585424027 = (28829610139 : Int) * 578585424027 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082P01LogDown = q11EdgeS005G039082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082P01LogH0 : Rat := ((49088694789546304980218547619553502036894889484233502797612908119521205521586770205019724262991951812820052576933036076 : Rat) / 49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905)
def q11EdgeS005G039082P01LogH1 : Rat := ((48911735237027805950150169312159172582472273842879372526906657661986235473401951683213577083851 : Rat) / 146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945)
def q11EdgeS005G039082P01LogH2 : Rat := ((87690533772811188209324800576693480347770293279329807616294477247640416 : Rat) / 437674980158282929296867151042330433532906360979373655092823654529665705)
def q11EdgeS005G039082P01LogH3 : Rat := ((37427278098874315304507157117136025854134682855 : Rat) / 261484975073609867302934579292063342092929432029)
def q11EdgeS005G039082P01LogH4 : Rat := ((12423745251341541623764 : Rat) / 111587030965501129632243)
def q11EdgeS005G039082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P01LogP1 : Rat := ((831146420766731599321 : Rat) / 334761092896503388896729)
def q11EdgeS005G039082P01LogP2 : Rat := ((690804372753348848340924507037338487661041 : Rat) / 112064989317261371701257676839455718039826899441)
def q11EdgeS005G039082P01LogP3 : Rat := ((574159581863952979848797742261419215084150458730797390473753161 : Rat) / 37514998299281393939731470089342608588534830941089170436527741816828489)
def q11EdgeS005G039082P01LogP4 : Rat := ((477210681415147740717685679263273662419553558572171163658862134724387711006909203681 : Rat) / 12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481)
def q11EdgeS005G039082P01LogP5 : Rat := ((396631949809853087443093121800909115211608538410561728769155010065249531307665139107319821039367670300601 : Rat) / 4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649)
def q11EdgeS005G039082P01LogP6 : Rat := ((329659225446189323573789061490742015707041676799334535056003446657964952034132424632322617665984386877442723350541637557491921 : Rat) / 1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121)
theorem q11EdgeS005G039082P01LogH6_exact : hsum (q11EdgeS005G039082P01LogY ^ 2) 6 0 = q11EdgeS005G039082P01LogH6 := by
  have hBridge1 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge8 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082P01LogH5_exact : hsum (q11EdgeS005G039082P01LogY ^ 2) 5 1 = q11EdgeS005G039082P01LogH5 := by
  have hBridge1 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge8 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (831146420766731599321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 334761092896503388896729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH6)) = q11EdgeS005G039082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 5 0 q11EdgeS005G039082P01LogH6 q11EdgeS005G039082P01LogH5 q11EdgeS005G039082P01LogH6_exact hBridge32
theorem q11EdgeS005G039082P01LogH4_exact : hsum (q11EdgeS005G039082P01LogY ^ 2) 4 2 = q11EdgeS005G039082P01LogH4 := by
  have hBridge1 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge8 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P01LogH4 = N3.frac (12423745251341541623764) (111587030965501129632243) := by simp only [q11EdgeS005G039082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (831146420766731599321 : Int) * (1 : Int) * (334761092896503388896729 : Int) = (75558765524248327211 : Int) * 334761092896503388896729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH5) = N3.frac (75558765524248327211) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (111587030965501129632243 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 334761092896503388896729 + (75558765524248327211 : Int) * 9) * (111587030965501129632243 : Int) = (12423745251341541623764 : Int) * 9 * 334761092896503388896729 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH5)) = N3.frac (12423745251341541623764) (111587030965501129632243) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111587030965501129632243 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (111587030965501129632243 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12423745251341541623764 : Int) * 111587030965501129632243 = (12423745251341541623764 : Int) * 111587030965501129632243 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH5)) = q11EdgeS005G039082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 4 1 q11EdgeS005G039082P01LogH5 q11EdgeS005G039082P01LogH4 q11EdgeS005G039082P01LogH5_exact hBridge32
theorem q11EdgeS005G039082P01LogH3_exact : hsum (q11EdgeS005G039082P01LogY ^ 2) 3 3 = q11EdgeS005G039082P01LogH3 := by
  have hBridge1 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge8 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P01LogH3 = N3.frac (37427278098874315304507157117136025854134682855) (261484975073609867302934579292063342092929432029) := by simp only [q11EdgeS005G039082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P01LogH4 = N3.frac (12423745251341541623764) (111587030965501129632243) := by simp only [q11EdgeS005G039082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (111587030965501129632243 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37354996439087123900419225613151906013275633147 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (831146420766731599321 : Int) * (12423745251341541623764 : Int) * (37354996439087123900419225613151906013275633147 : Int) = (10325951398170200583990214854874262979864244 : Int) * 334761092896503388896729 * 111587030965501129632243 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH4) = N3.frac (10325951398170200583990214854874262979864244) (37354996439087123900419225613151906013275633147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37354996439087123900419225613151906013275633147 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (261484975073609867302934579292063342092929432029 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37354996439087123900419225613151906013275633147 + (10325951398170200583990214854874262979864244 : Int) * 7) * (261484975073609867302934579292063342092929432029 : Int) = (37427278098874315304507157117136025854134682855 : Int) * 7 * 37354996439087123900419225613151906013275633147 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH4)) = N3.frac (37427278098874315304507157117136025854134682855) (261484975073609867302934579292063342092929432029) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261484975073609867302934579292063342092929432029 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (261484975073609867302934579292063342092929432029 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37427278098874315304507157117136025854134682855 : Int) * 261484975073609867302934579292063342092929432029 = (37427278098874315304507157117136025854134682855 : Int) * 261484975073609867302934579292063342092929432029 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH4)) = q11EdgeS005G039082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 3 2 q11EdgeS005G039082P01LogH4 q11EdgeS005G039082P01LogH3 q11EdgeS005G039082P01LogH4_exact hBridge32
theorem q11EdgeS005G039082P01LogH2_exact : hsum (q11EdgeS005G039082P01LogY ^ 2) 2 4 = q11EdgeS005G039082P01LogH2 := by
  have hBridge1 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge8 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P01LogH2 = N3.frac (87690533772811188209324800576693480347770293279329807616294477247640416) (437674980158282929296867151042330433532906360979373655092823654529665705) := by simp only [q11EdgeS005G039082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P01LogH3 = N3.frac (37427278098874315304507157117136025854134682855) (261484975073609867302934579292063342092929432029) := by simp only [q11EdgeS005G039082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (261484975073609867302934579292063342092929432029 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87534996031656585859373430208466086706581272195874731018564730905933141 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (831146420766731599321 : Int) * (37427278098874315304507157117136025854134682855 : Int) * (87534996031656585859373430208466086706581272195874731018564730905933141 : Int) = (31107548230920469990274073645478728237804216691015319545949268341455 : Int) * 334761092896503388896729 * 261484975073609867302934579292063342092929432029 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH3) = N3.frac (31107548230920469990274073645478728237804216691015319545949268341455) (87534996031656585859373430208466086706581272195874731018564730905933141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87534996031656585859373430208466086706581272195874731018564730905933141 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (437674980158282929296867151042330433532906360979373655092823654529665705 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 87534996031656585859373430208466086706581272195874731018564730905933141 + (31107548230920469990274073645478728237804216691015319545949268341455 : Int) * 5) * (437674980158282929296867151042330433532906360979373655092823654529665705 : Int) = (87690533772811188209324800576693480347770293279329807616294477247640416 : Int) * 5 * 87534996031656585859373430208466086706581272195874731018564730905933141 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH3)) = N3.frac (87690533772811188209324800576693480347770293279329807616294477247640416) (437674980158282929296867151042330433532906360979373655092823654529665705) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437674980158282929296867151042330433532906360979373655092823654529665705 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (437674980158282929296867151042330433532906360979373655092823654529665705 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (87690533772811188209324800576693480347770293279329807616294477247640416 : Int) * 437674980158282929296867151042330433532906360979373655092823654529665705 = (87690533772811188209324800576693480347770293279329807616294477247640416 : Int) * 437674980158282929296867151042330433532906360979373655092823654529665705 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH3)) = q11EdgeS005G039082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 2 3 q11EdgeS005G039082P01LogH3 q11EdgeS005G039082P01LogH2 q11EdgeS005G039082P01LogH3_exact hBridge32
theorem q11EdgeS005G039082P01LogH1_exact : hsum (q11EdgeS005G039082P01LogY ^ 2) 1 5 = q11EdgeS005G039082P01LogH1 := by
  have hBridge1 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge8 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P01LogH1 = N3.frac (48911735237027805950150169312159172582472273842879372526906657661986235473401951683213577083851) (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945) := by simp only [q11EdgeS005G039082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P01LogH2 = N3.frac (87690533772811188209324800576693480347770293279329807616294477247640416) (437674980158282929296867151042330433532906360979373655092823654529665705) := by simp only [q11EdgeS005G039082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (437674980158282929296867151042330433532906360979373655092823654529665705 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (831146420766731599321 : Int) * (87690533772811188209324800576693480347770293279329807616294477247640416 : Int) * (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 : Int) = (72883673280396215621066205018430664100107209546504629841965649614816496445493702333197757536 : Int) * 334761092896503388896729 * 437674980158282929296867151042330433532906360979373655092823654529665705 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH2) = N3.frac (72883673280396215621066205018430664100107209546504629841965649614816496445493702333197757536) (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 + (72883673280396215621066205018430664100107209546504629841965649614816496445493702333197757536 : Int) * 3) * (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 : Int) = (48911735237027805950150169312159172582472273842879372526906657661986235473401951683213577083851 : Int) * 3 * 146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH2)) = N3.frac (48911735237027805950150169312159172582472273842879372526906657661986235473401951683213577083851) (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48911735237027805950150169312159172582472273842879372526906657661986235473401951683213577083851 : Int) * 146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 = (48911735237027805950150169312159172582472273842879372526906657661986235473401951683213577083851 : Int) * 146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH2)) = q11EdgeS005G039082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 1 4 q11EdgeS005G039082P01LogH2 q11EdgeS005G039082P01LogH1 q11EdgeS005G039082P01LogH2_exact hBridge32
theorem q11EdgeS005G039082P01LogH0_exact : hsum (q11EdgeS005G039082P01LogY ^ 2) 0 6 = q11EdgeS005G039082P01LogH0 := by
  have hBridge1 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge8 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P01LogH0 = N3.frac (49088694789546304980218547619553502036894889484233502797612908119521205521586770205019724262991951812820052576933036076) (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905) := by simp only [q11EdgeS005G039082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P01LogH1 = N3.frac (48911735237027805950150169312159172582472273842879372526906657661986235473401951683213577083851) (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945) := by simp only [q11EdgeS005G039082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (831146420766731599321 : Int) * (48911735237027805950150169312159172582472273842879372526906657661986235473401951683213577083851 : Int) * (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 : Int) = (40652813675745685339773652360901238078914722039647853263275198155161520437052382312525520659389912369742392551665171 : Int) * 334761092896503388896729 * 146516554691242229203587309321422225755116499899998603691194076037114256930869373942641137978945 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH1) = N3.frac (40652813675745685339773652360901238078914722039647853263275198155161520437052382312525520659389912369742392551665171) (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 + (40652813675745685339773652360901238078914722039647853263275198155161520437052382312525520659389912369742392551665171 : Int) * 1) * (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 : Int) = (49088694789546304980218547619553502036894889484233502797612908119521205521586770205019724262991951812820052576933036076 : Int) * 1 * 49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH1)) = N3.frac (49088694789546304980218547619553502036894889484233502797612908119521205521586770205019724262991951812820052576933036076) (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49088694789546304980218547619553502036894889484233502797612908119521205521586770205019724262991951812820052576933036076 : Int) * 49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 = (49088694789546304980218547619553502036894889484233502797612908119521205521586770205019724262991951812820052576933036076 : Int) * 49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P01LogY ^ 2) * q11EdgeS005G039082P01LogH1)) = q11EdgeS005G039082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 0 5 q11EdgeS005G039082P01LogH1 q11EdgeS005G039082P01LogH0 q11EdgeS005G039082P01LogH1_exact hBridge32
theorem q11EdgeS005G039082P01LogP0_exact : (q11EdgeS005G039082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P01LogP0 := by
  have hBridge1 : q11EdgeS005G039082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082P01LogP1_exact : (q11EdgeS005G039082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P01LogP1 := by
  have hBridge1 : q11EdgeS005G039082P01LogP1 = N3.frac (831146420766731599321) (334761092896503388896729) := by simp only [q11EdgeS005G039082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge10 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (831146420766731599321 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 1 * 334761092896503388896729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P01LogP0 * (q11EdgeS005G039082P01LogY ^ 2)) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (831146420766731599321 : Int) * 334761092896503388896729 = (831146420766731599321 : Int) * 334761092896503388896729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P01LogP0 * (q11EdgeS005G039082P01LogY ^ 2)) = q11EdgeS005G039082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 0 q11EdgeS005G039082P01LogP0 q11EdgeS005G039082P01LogP1 q11EdgeS005G039082P01LogP0_exact hBridge19
theorem q11EdgeS005G039082P01LogP2_exact : (q11EdgeS005G039082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P01LogP2 := by
  have hBridge1 : q11EdgeS005G039082P01LogP2 = N3.frac (690804372753348848340924507037338487661041) (112064989317261371701257676839455718039826899441) := by simp only [q11EdgeS005G039082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P01LogP1 = N3.frac (831146420766731599321) (334761092896503388896729) := by simp only [q11EdgeS005G039082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge10 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge9.trans hBridge8
  have hInt11 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (112064989317261371701257676839455718039826899441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (831146420766731599321 : Int) * (831146420766731599321 : Int) * (112064989317261371701257676839455718039826899441 : Int) = (690804372753348848340924507037338487661041 : Int) * 334761092896503388896729 * 334761092896503388896729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P01LogP1 * (q11EdgeS005G039082P01LogY ^ 2)) = N3.frac (690804372753348848340924507037338487661041) (112064989317261371701257676839455718039826899441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (112064989317261371701257676839455718039826899441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (112064989317261371701257676839455718039826899441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (690804372753348848340924507037338487661041 : Int) * 112064989317261371701257676839455718039826899441 = (690804372753348848340924507037338487661041 : Int) * 112064989317261371701257676839455718039826899441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P01LogP1 * (q11EdgeS005G039082P01LogY ^ 2)) = q11EdgeS005G039082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 1 q11EdgeS005G039082P01LogP1 q11EdgeS005G039082P01LogP2 q11EdgeS005G039082P01LogP1_exact hBridge19
theorem q11EdgeS005G039082P01LogP3_exact : (q11EdgeS005G039082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P01LogP3 := by
  have hBridge1 : q11EdgeS005G039082P01LogP3 = N3.frac (574159581863952979848797742261419215084150458730797390473753161) (37514998299281393939731470089342608588534830941089170436527741816828489) := by simp only [q11EdgeS005G039082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P01LogP2 = N3.frac (690804372753348848340924507037338487661041) (112064989317261371701257676839455718039826899441) := by simp only [q11EdgeS005G039082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge10 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge9.trans hBridge8
  have hInt11 : (112064989317261371701257676839455718039826899441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37514998299281393939731470089342608588534830941089170436527741816828489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (690804372753348848340924507037338487661041 : Int) * (831146420766731599321 : Int) * (37514998299281393939731470089342608588534830941089170436527741816828489 : Int) = (574159581863952979848797742261419215084150458730797390473753161 : Int) * 112064989317261371701257676839455718039826899441 * 334761092896503388896729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P01LogP2 * (q11EdgeS005G039082P01LogY ^ 2)) = N3.frac (574159581863952979848797742261419215084150458730797390473753161) (37514998299281393939731470089342608588534830941089170436527741816828489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37514998299281393939731470089342608588534830941089170436527741816828489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37514998299281393939731470089342608588534830941089170436527741816828489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (574159581863952979848797742261419215084150458730797390473753161 : Int) * 37514998299281393939731470089342608588534830941089170436527741816828489 = (574159581863952979848797742261419215084150458730797390473753161 : Int) * 37514998299281393939731470089342608588534830941089170436527741816828489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P01LogP2 * (q11EdgeS005G039082P01LogY ^ 2)) = q11EdgeS005G039082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 2 q11EdgeS005G039082P01LogP2 q11EdgeS005G039082P01LogP3 q11EdgeS005G039082P01LogP2_exact hBridge19
theorem q11EdgeS005G039082P01LogP4_exact : (q11EdgeS005G039082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P01LogP4 := by
  have hBridge1 : q11EdgeS005G039082P01LogP4 = N3.frac (477210681415147740717685679263273662419553558572171163658862134724387711006909203681) (12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481) := by simp only [q11EdgeS005G039082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P01LogP3 = N3.frac (574159581863952979848797742261419215084150458730797390473753161) (37514998299281393939731470089342608588534830941089170436527741816828489) := by simp only [q11EdgeS005G039082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge10 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge9.trans hBridge8
  have hInt11 : (37514998299281393939731470089342608588534830941089170436527741816828489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (574159581863952979848797742261419215084150458730797390473753161 : Int) * (831146420766731599321 : Int) * (12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481 : Int) = (477210681415147740717685679263273662419553558572171163658862134724387711006909203681 : Int) * 37514998299281393939731470089342608588534830941089170436527741816828489 * 334761092896503388896729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P01LogP3 * (q11EdgeS005G039082P01LogY ^ 2)) = N3.frac (477210681415147740717685679263273662419553558572171163658862134724387711006909203681) (12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (477210681415147740717685679263273662419553558572171163658862134724387711006909203681 : Int) * 12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481 = (477210681415147740717685679263273662419553558572171163658862134724387711006909203681 : Int) * 12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P01LogP3 * (q11EdgeS005G039082P01LogY ^ 2)) = q11EdgeS005G039082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 3 q11EdgeS005G039082P01LogP3 q11EdgeS005G039082P01LogP4 q11EdgeS005G039082P01LogP3_exact hBridge19
theorem q11EdgeS005G039082P01LogP5_exact : (q11EdgeS005G039082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P01LogP5 := by
  have hBridge1 : q11EdgeS005G039082P01LogP5 = N3.frac (396631949809853087443093121800909115211608538410561728769155010065249531307665139107319821039367670300601) (4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649) := by simp only [q11EdgeS005G039082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P01LogP4 = N3.frac (477210681415147740717685679263273662419553558572171163658862134724387711006909203681) (12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481) := by simp only [q11EdgeS005G039082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge10 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge9.trans hBridge8
  have hInt11 : (12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (477210681415147740717685679263273662419553558572171163658862134724387711006909203681 : Int) * (831146420766731599321 : Int) * (4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649 : Int) = (396631949809853087443093121800909115211608538410561728769155010065249531307665139107319821039367670300601 : Int) * 12558561830677905360307483656121905064724271419999880316388063660324079165503089195083526112481 * 334761092896503388896729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P01LogP4 * (q11EdgeS005G039082P01LogY ^ 2)) = N3.frac (396631949809853087443093121800909115211608538410561728769155010065249531307665139107319821039367670300601) (4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (396631949809853087443093121800909115211608538410561728769155010065249531307665139107319821039367670300601 : Int) * 4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649 = (396631949809853087443093121800909115211608538410561728769155010065249531307665139107319821039367670300601 : Int) * 4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P01LogP4 * (q11EdgeS005G039082P01LogY ^ 2)) = q11EdgeS005G039082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 4 q11EdgeS005G039082P01LogP4 q11EdgeS005G039082P01LogP5 q11EdgeS005G039082P01LogP4_exact hBridge19
theorem q11EdgeS005G039082P01LogP6_exact : (q11EdgeS005G039082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P01LogP6 := by
  have hBridge1 : q11EdgeS005G039082P01LogP6 = N3.frac (329659225446189323573789061490742015707041676799334535056003446657964952034132424632322617665984386877442723350541637557491921) (1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121) := by simp only [q11EdgeS005G039082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P01LogP5 = N3.frac (396631949809853087443093121800909115211608538410561728769155010065249531307665139107319821039367670300601) (4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649) := by simp only [q11EdgeS005G039082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge10 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge9.trans hBridge8
  have hInt11 : (4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (396631949809853087443093121800909115211608538410561728769155010065249531307665139107319821039367670300601 : Int) * (831146420766731599321 : Int) * (1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121 : Int) = (329659225446189323573789061490742015707041676799334535056003446657964952034132424632322617665984386877442723350541637557491921 : Int) * 4204117883646047939561037768616508639898512122473758995229968536117089485812832956232045606485648162895740872946974649 * 334761092896503388896729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P01LogP5 * (q11EdgeS005G039082P01LogY ^ 2)) = N3.frac (329659225446189323573789061490742015707041676799334535056003446657964952034132424632322617665984386877442723350541637557491921) (1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (329659225446189323573789061490742015707041676799334535056003446657964952034132424632322617665984386877442723350541637557491921 : Int) * 1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121 = (329659225446189323573789061490742015707041676799334535056003446657964952034132424632322617665984386877442723350541637557491921 : Int) * 1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P01LogP5 * (q11EdgeS005G039082P01LogY ^ 2)) = q11EdgeS005G039082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01LogY ^ 2) 5 q11EdgeS005G039082P01LogP5 q11EdgeS005G039082P01LogP6 q11EdgeS005G039082P01LogP5_exact hBridge19
def q11EdgeS005G039082P01LogPositive : QI := ⟨((-707291784947 : Rat) / 549755813888), ((-353645892473 : Rat) / 274877906944)⟩
theorem q11EdgeS005G039082P01LogPositive_exact : logPos q11EdgeS005G039082P01LogArgument q11EdgeS005G039082P01LogK = q11EdgeS005G039082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082P01LogArgument q11EdgeS005G039082P01LogK q11EdgeS005G039082P01LogDown q11EdgeS005G039082P01LogUp q11EdgeS005G039082P01LogY q11EdgeS005G039082P01LogH0 q11EdgeS005G039082P01LogP6 q11EdgeS005G039082P01LogPositive
    q11EdgeS005G039082P01LogDown_exact q11EdgeS005G039082P01LogUp_exact q11EdgeS005G039082P01LogY_exact q11EdgeS005G039082P01LogH0_exact q11EdgeS005G039082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P01LogDown = N3.frac (303707517083) (274877906944) := by simp only [q11EdgeS005G039082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P01LogUp = N3.frac (1214830068333) (1099511627776) := by simp only [q11EdgeS005G039082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P01LogY = N3.frac (28829610139) (578585424027) := by simp only [q11EdgeS005G039082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082P01LogH0 = N3.frac (49088694789546304980218547619553502036894889484233502797612908119521205521586770205019724262991951812820052576933036076) (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905) := by simp only [q11EdgeS005G039082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082P01LogP6 = N3.frac (329659225446189323573789061490742015707041676799334535056003446657964952034132424632322617665984386877442723350541637557491921) (1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121) := by simp only [q11EdgeS005G039082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (303707517083 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (578585424027 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 578585424027 ≤ (28829610139 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G039082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28829610139 : Int) * (49088694789546304980218547619553502036894889484233502797612908119521205521586770205019724262991951812820052576933036076 : Int) * (28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435 : Int) = (1415207933014980625267694834888533956975822057951942672897545960919823970530640733670899751307337076458276417954461734380702374564 : Int) * 578585424027 * 49048041975870559294878773967192600798815974762193854944349632921366044001149717822707198742332561900450310184381370905 := by decide +kernel
  have hBridge21 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogH0) = N3.frac (1415207933014980625267694834888533956975822057951942672897545960919823970530640733670899751307337076458276417954461734380702374564) (28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1415207933014980625267694834888533956975822057951942672897545960919823970530640733670899751307337076458276417954461734380702374564 : Int) * (28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435 : Int) = (2830415866029961250535389669777067913951644115903885345795091921839647941061281467341799502614674152916552835908923468761404749128 : Int) * 1 * 28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogH0)) = N3.frac (2830415866029961250535389669777067913951644115903885345795091921839647941061281467341799502614674152916552835908923468761404749128) (28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (814286717491376186876506577194078553973005587532076506676876484630472835910399082168498000704802544535240123031810734443554359892186646766564799522928267 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28829610139 : Int) * (329659225446189323573789061490742015707041676799334535056003446657964952034132424632322617665984386877442723350541637557491921 : Int) * (814286717491376186876506577194078553973005587532076506676876484630472835910399082168498000704802544535240123031810734443554359892186646766564799522928267 : Int) = (9503946948338346521816460841800790470661025979149655980303407898589412046269872823248661485382283995337621287498547245269132281072187019 : Int) * 578585424027 * 1407375097395085879741829200386232276675150592908554572692355815669112377928368012195952009284478345732676472847038866427931842435478442023121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) = N3.frac (9503946948338346521816460841800790470661025979149655980303407898589412046269872823248661485382283995337621287498547245269132281072187019) (814286717491376186876506577194078553973005587532076506676876484630472835910399082168498000704802544535240123031810734443554359892186646766564799522928267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (578585424027 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (28829610139 : Int) * (28829610139 : Int) * (334761092896503388896729 : Int) = (831146420766731599321 : Int) * 578585424027 * 578585424027 := by decide +kernel
  have hBridge36 : (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) = N3.frac (831146420766731599321) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G039082P01LogY ^ 2) = (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogY) := pow_two q11EdgeS005G039082P01LogY
  have hBridge38 : (q11EdgeS005G039082P01LogY ^ 2) = N3.frac (831146420766731599321) (334761092896503388896729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 334761092896503388896729 - (831146420766731599321 : Int) * 1) * (334761092896503388896729 : Int) = (333929946475736657297408 : Int) * 1 * 334761092896503388896729 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2)) = N3.frac (333929946475736657297408) (334761092896503388896729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (814286717491376186876506577194078553973005587532076506676876484630472835910399082168498000704802544535240123031810734443554359892186646766564799522928267 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (334761092896503388896729 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (812265002587577349366545929466174266044058833407520839789588678119423208069871796186688614306803331504256284941770485969273358353692998121741174265872384 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (333929946475736657297408 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (9503946948338346521816460841800790470661025979149655980303407898589412046269872823248661485382283995337621287498547245269132281072187019 : Int) * 334761092896503388896729 * (812265002587577349366545929466174266044058833407520839789588678119423208069871796186688614306803331504256284941770485969273358353692998121741174265872384 : Int) = (9503946948338346521816460841800790470661025979149655980303407898589412046269872823248661485382283995337621287498547245269132281072187019 : Int) * 814286717491376186876506577194078553973005587532076506676876484630472835910399082168498000704802544535240123031810734443554359892186646766564799522928267 * (333929946475736657297408 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) / ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2))) = N3.frac (9503946948338346521816460841800790470661025979149655980303407898589412046269872823248661485382283995337621287498547245269132281072187019) (812265002587577349366545929466174266044058833407520839789588678119423208069871796186688614306803331504256284941770485969273358353692998121741174265872384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (812265002587577349366545929466174266044058833407520839789588678119423208069871796186688614306803331504256284941770485969273358353692998121741174265872384 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (406132501293788674683272964733087133022029416703760419894794339059711604034935898093344307153401665752128142470885242984636679176846499060870587132936192 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (9503946948338346521816460841800790470661025979149655980303407898589412046269872823248661485382283995337621287498547245269132281072187019 : Int) * (406132501293788674683272964733087133022029416703760419894794339059711604034935898093344307153401665752128142470885242984636679176846499060870587132936192 : Int) = (9503946948338346521816460841800790470661025979149655980303407898589412046269872823248661485382283995337621287498547245269132281072187019 : Int) * 1 * 812265002587577349366545929466174266044058833407520839789588678119423208069871796186688614306803331504256284941770485969273358353692998121741174265872384 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) / ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2)))) = N3.frac (9503946948338346521816460841800790470661025979149655980303407898589412046269872823248661485382283995337621287498547245269132281072187019) (406132501293788674683272964733087133022029416703760419894794339059711604034935898093344307153401665752128142470885242984636679176846499060870587132936192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G039082P01LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G039082P01LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G039082P01LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G039082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1214830068333 : Int) * 274877906944 - (303707517083 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G039082P01LogUp - q11EdgeS005G039082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1214830068332 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (303707517083 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1214830068332 : Int) = (1 : Int) * 1099511627776 * (303707517083 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G039082P01LogUp - q11EdgeS005G039082P01LogDown) / q11EdgeS005G039082P01LogDown) = N3.frac (1) (1214830068332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (406132501293788674683272964733087133022029416703760419894794339059711604034935898093344307153401665752128142470885242984636679176846499060870587132936192 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2830415866029961250535389669777067913951644115903885345795091921839647941061281467341799502614674152916552835908923468761404749128 : Int) * 406132501293788674683272964733087133022029416703760419894794339059711604034935898093344307153401665752128142470885242984636679176846499060870587132936192 - (9503946948338346521816460841800790470661025979149655980303407898589412046269872823248661485382283995337621287498547245269132281072187019 : Int) * 28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435) * (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 : Int) = (1417740927971190833821882447014519603177136379656402357190958569963348632046020053732819826127462639899414978811559660330378229670624901669575535560444671 : Int) * 28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435 * 406132501293788674683272964733087133022029416703760419894794339059711604034935898093344307153401665752128142470885242984636679176846499060870587132936192 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) / ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2))))) = N3.frac (1417740927971190833821882447014519603177136379656402357190958569963348632046020053732819826127462639899414978811559660330378229670624901669575535560444671) (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G039082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1417740927971190833821882447014519603177136379656402357190958569963348632046020053732819826127462639899414978811559660330378229670624901669575535560444671 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720) * (1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000 : Int) = (-1744073004380909576356835927384000392939354966991213118959568590481768914024257841520511485549933281308872408324102827940740614491201504369151392330010576661511343668017 : Int) * 14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) / ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2))))) + ((q11EdgeS005G039082P01LogK : Rat) * L2.hi)) = N3.frac (-1744073004380909576356835927384000392939354966991213118959568590481768914024257841520511485549933281308872408324102827940740614491201504369151392330010576661511343668017) (1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (406132501293788674683272964733087133022029416703760419894794339059711604034935898093344307153401665752128142470885242984636679176846499060870587132936192 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2830415866029961250535389669777067913951644115903885345795091921839647941061281467341799502614674152916552835908923468761404749128 : Int) * 406132501293788674683272964733087133022029416703760419894794339059711604034935898093344307153401665752128142470885242984636679176846499060870587132936192 + (9503946948338346521816460841800790470661025979149655980303407898589412046269872823248661485382283995337621287498547245269132281072187019 : Int) * 28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435) * (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 : Int) = (1417740927971191499098168830698776130329395305711735303462777110439267253284572954991663065018560267305718955571439333963868354568932070508835210613536001 : Int) * 28378482164303162452093081565370019919959879677325262051750262851550371316484749161962443793397846442221267680273972037748985734435 * 406132501293788674683272964733087133022029416703760419894794339059711604034935898093344307153401665752128142470885242984636679176846499060870587132936192 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) / ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2))))) = N3.frac (1417740927971191499098168830698776130329395305711735303462777110439267253284572954991663065018560267305718955571439333963868354568932070508835210613536001) (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1214830068332 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1417740927971191499098168830698776130329395305711735303462777110439267253284572954991663065018560267305718955571439333963868354568932070508835210613536001 : Int) * 1214830068332 + (1 : Int) * 14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720) * (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 : Int) = (1417740927982892425767525763309443165728223278994464540664012985632889388181226959570955077498565909219915620965311682598982450014258506142745821753160961 : Int) * 14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 * 1214830068332 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) / ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2))))) + ((q11EdgeS005G039082P01LogUp - q11EdgeS005G039082P01LogDown) / q11EdgeS005G039082P01LogDown)) = N3.frac (1417740927982892425767525763309443165728223278994464540664012985632889388181226959570955077498565909219915620965311682598982450014258506142745821753160961) (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G039082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1417740927982892425767525763309443165728223278994464540664012985632889388181226959570955077498565909219915620965311682598982450014258506142745821753160961 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720) * (1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000 : Int) = (-1744073004379793625584162073377663344429860566311684092662514635895853922118297519181232781511928522265461654725461419128098212765757133004358105650256744327540230358223 : Int) * 14214637545282603613914553765658049655771029584631614696317801867089906141222756433267050750369058301324484986480983504462283771189627467130470549652766720 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) / ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2))))) + ((q11EdgeS005G039082P01LogUp - q11EdgeS005G039082P01LogDown) / q11EdgeS005G039082P01LogDown)) + ((q11EdgeS005G039082P01LogK : Rat) * L2.lo)) = N3.frac (-1744073004379793625584162073377663344429860566311684092662514635895853922118297519181232781511928522265461654725461419128098212765757133004358105650256744327540230358223) (1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1414583569894 : Int) * 1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000 ≤ (-1744073004380909576356835927384000392939354966991213118959568590481768914024257841520511485549933281308872408324102827940740614491201504369151392330010576661511343668017 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-1744073004380909576356835927384000392939354966991213118959568590481768914024257841520511485549933281308872408324102827940740614491201504369151392330010576661511343668017 : Int) * 1099511627776 < ((-1414583569894 : Int)+1) * 1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) / ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2))))) + ((q11EdgeS005G039082P01LogK : Rat) * L2.hi))) = N3.frac (-1414583569894) 1099511627776 := root129_rdn_cert (-1414583569894 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1414583569892 : Int)-1) * 1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000 < (-1744073004379793625584162073377663344429860566311684092662514635895853922118297519181232781511928522265461654725461419128098212765757133004358105650256744327540230358223 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-1744073004379793625584162073377663344429860566311684092662514635895853922118297519181232781511928522265461654725461419128098212765757133004358105650256744327540230358223 : Int) * 1099511627776 ≤ (-1414583569892 : Int) * 1355613474396000253097014786306195226266005476439630002624302088459959615824008601500229907071023779041718004844759321638325097197497126305625014272000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) / ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2))))) + ((q11EdgeS005G039082P01LogUp - q11EdgeS005G039082P01LogDown) / q11EdgeS005G039082P01LogDown)) + ((q11EdgeS005G039082P01LogK : Rat) * L2.lo))) = N3.frac (-1414583569892) 1099511627776 := root129_rup_cert (-1414583569892 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G039082P01LogPositive.lo = N3.frac (-707291784947) (549755813888) := by simp only [q11EdgeS005G039082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G039082P01LogPositive.hi = N3.frac (-353645892473) (274877906944) := by simp only [q11EdgeS005G039082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1414583569894 : Int) * 549755813888 = (-707291784947 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) / ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2))))) + ((q11EdgeS005G039082P01LogK : Rat) * L2.hi))) = q11EdgeS005G039082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1414583569892 : Int) * 274877906944 = (-353645892473 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P01LogY * q11EdgeS005G039082P01LogP6) / ((1 : Rat) - (q11EdgeS005G039082P01LogY ^ 2))))) + ((q11EdgeS005G039082P01LogUp - q11EdgeS005G039082P01LogDown) / q11EdgeS005G039082P01LogDown)) + ((q11EdgeS005G039082P01LogK : Rat) * L2.lo))) = q11EdgeS005G039082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G039082P01LogValue : QI := ⟨((-707291784947 : Rat) / 549755813888), ((-353645892473 : Rat) / 274877906944)⟩
theorem q11EdgeS005G039082P01LogValue_exact : logI q11EdgeS005G039082P01LogArgument = q11EdgeS005G039082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082P01LogArgument q11EdgeS005G039082P01LogK q11EdgeS005G039082P01LogPositive q11EdgeS005G039082P01LogValue q11EdgeS005G039082P01LogK_exact q11EdgeS005G039082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P01LogArgument = N3.frac (76127173519718381623924357799310423114839540103169) (275603031754268317098307283529882291658230006250000) := by simp only [q11EdgeS005G039082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (275603031754268317098307283529882291658230006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 275603031754268317098307283529882291658230006250000 < (76127173519718381623924357799310423114839540103169 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P01LogPositive.lo = N3.frac (-707291784947) (549755813888) := by simp only [q11EdgeS005G039082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082P01LogPositive.hi = N3.frac (-353645892473) (274877906944) := by simp only [q11EdgeS005G039082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082P01LogValue.lo = N3.frac (-707291784947) (549755813888) := by simp only [q11EdgeS005G039082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082P01LogValue.hi = N3.frac (-353645892473) (274877906944) := by simp only [q11EdgeS005G039082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-707291784947 : Int) * 549755813888 = (-707291784947 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P01LogPositive.lo = q11EdgeS005G039082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-353645892473 : Int) * 274877906944 = (-353645892473 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082P01LogPositive.hi = q11EdgeS005G039082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082P01AtanMagnitude : Rat := ((8712609204671371421940737 : Rat) / 466491550185075000000000)
def q11EdgeS005G039082P01AtanReduced : Rat := ((466491550185075000000000 : Rat) / 8712609204671371421940737)
def q11EdgeS005G039082P01AtanRatio : Rat := ((466491550185075000000000 : Rat) / 8712609204671371421940737)
def q11EdgeS005G039082P01AtanDown : Rat := ((14717545331 : Rat) / 274877906944)
def q11EdgeS005G039082P01AtanUp : Rat := ((58870181325 : Rat) / 1099511627776)
def q11EdgeS005G039082P01AtanIndex : Nat := 0
theorem q11EdgeS005G039082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082P01AtanArgument = q11EdgeS005G039082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082P01AtanArgument = N3.frac (-8712609204671371421940737) (466491550185075000000000) := by simp only [q11EdgeS005G039082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (466491550185075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-8712609204671371421940737 : Int) * 1 < (0 : Int) * 466491550185075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G039082P01AtanArgument) = N3.frac (8712609204671371421940737) (466491550185075000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-8712609204671371421940737) (466491550185075000000000))
  have hBridge8 : q11EdgeS005G039082P01AtanMagnitude = N3.frac (8712609204671371421940737) (466491550185075000000000) := by simp only [q11EdgeS005G039082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8712609204671371421940737 : Int) * 466491550185075000000000 = (8712609204671371421940737 : Int) * 466491550185075000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G039082P01AtanArgument) = q11EdgeS005G039082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G039082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082P01AtanMagnitude = q11EdgeS005G039082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G039082P01AtanMagnitude = N3.frac (8712609204671371421940737) (466491550185075000000000) := by simp only [q11EdgeS005G039082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (466491550185075000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 466491550185075000000000 < (8712609204671371421940737 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (466491550185075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8712609204671371421940737 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8712609204671371421940737 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 466491550185075000000000 * (8712609204671371421940737 : Int) = (466491550185075000000000 : Int) * 1 * (8712609204671371421940737 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082P01AtanMagnitude) = N3.frac (466491550185075000000000) (8712609204671371421940737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082P01AtanReduced = N3.frac (466491550185075000000000) (8712609204671371421940737) := by simp only [q11EdgeS005G039082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (8712609204671371421940737 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8712609204671371421940737 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (466491550185075000000000 : Int) * 8712609204671371421940737 = (466491550185075000000000 : Int) * 8712609204671371421940737 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082P01AtanMagnitude) = q11EdgeS005G039082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082P01AtanIndex_exact : atIdx q11EdgeS005G039082P01AtanReduced = q11EdgeS005G039082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G039082P01AtanReduced = N3.frac (466491550185075000000000) (8712609204671371421940737) := by simp only [q11EdgeS005G039082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8712609204671371421940737 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (466491550185075000000000 : Int) * 8 < (1 : Int) * 8712609204671371421940737 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082P01AtanIndex]
theorem q11EdgeS005G039082P01AtanRatio_exact : (q11EdgeS005G039082P01AtanReduced - (q11EdgeS005G039082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082P01AtanReduced * ((q11EdgeS005G039082P01AtanIndex : Rat) / 4)) = q11EdgeS005G039082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G039082P01AtanReduced = N3.frac (466491550185075000000000) (8712609204671371421940737) := by simp only [q11EdgeS005G039082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8712609204671371421940737 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8712609204671371421940737 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((466491550185075000000000 : Int) * 1 - (0 : Int) * 8712609204671371421940737) * (8712609204671371421940737 : Int) = (466491550185075000000000 : Int) * 8712609204671371421940737 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P01AtanReduced - ((q11EdgeS005G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (466491550185075000000000) (8712609204671371421940737) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8712609204671371421940737 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (466491550185075000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8712609204671371421940737 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P01AtanReduced * ((q11EdgeS005G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082P01AtanReduced * ((q11EdgeS005G039082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8712609204671371421940737 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8712609204671371421940737 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (466491550185075000000000 : Int) * 1 * (8712609204671371421940737 : Int) = (466491550185075000000000 : Int) * 8712609204671371421940737 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082P01AtanReduced - ((q11EdgeS005G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P01AtanReduced * ((q11EdgeS005G039082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (466491550185075000000000) (8712609204671371421940737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082P01AtanRatio = N3.frac (466491550185075000000000) (8712609204671371421940737) := by simp only [q11EdgeS005G039082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8712609204671371421940737 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8712609204671371421940737 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (466491550185075000000000 : Int) * 8712609204671371421940737 = (466491550185075000000000 : Int) * 8712609204671371421940737 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082P01AtanReduced - ((q11EdgeS005G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P01AtanReduced * ((q11EdgeS005G039082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082P01AtanDown_exact : rdn q11EdgeS005G039082P01AtanRatio = q11EdgeS005G039082P01AtanDown := by
  have hBridge1 : q11EdgeS005G039082P01AtanRatio = N3.frac (466491550185075000000000) (8712609204671371421940737) := by simp only [q11EdgeS005G039082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8712609204671371421940737 : Nat) := by decide +kernel
  have hInt3 : (58870181324 : Int) * 8712609204671371421940737 ≤ (466491550185075000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (466491550185075000000000 : Int) * 1099511627776 < ((58870181324 : Int)+1) * 8712609204671371421940737 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082P01AtanRatio) = N3.frac (58870181324) 1099511627776 := root129_rdn_cert (58870181324 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58870181324 : Int) * 274877906944 = (14717545331 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082P01AtanRatio) = q11EdgeS005G039082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082P01AtanUp_exact : rup q11EdgeS005G039082P01AtanRatio = q11EdgeS005G039082P01AtanUp := by
  have hBridge1 : q11EdgeS005G039082P01AtanRatio = N3.frac (466491550185075000000000) (8712609204671371421940737) := by simp only [q11EdgeS005G039082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8712609204671371421940737 : Nat) := by decide +kernel
  have hInt3 : ((58870181325 : Int)-1) * 8712609204671371421940737 < (466491550185075000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (466491550185075000000000 : Int) * 1099511627776 ≤ (58870181325 : Int) * 8712609204671371421940737 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082P01AtanRatio) = N3.frac (58870181325) 1099511627776 := root129_rup_cert (58870181325 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P01AtanUp = N3.frac (58870181325) (1099511627776) := by simp only [q11EdgeS005G039082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58870181325 : Int) * 1099511627776 = (58870181325 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082P01AtanRatio) = q11EdgeS005G039082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082P01AtanH0 : Rat := ((8524856950024076207281080840534614226481425061599628020952477531781519628646831830926366414943545072182312527668948653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G039082P01AtanH1 : Rat := ((37579806653593512712809228982180231151342731726044787519286478814325585411980154541500655424667 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G039082P01AtanH2 : Rat := ((298321132068256298138800235476380805365927880082866412999141517042730333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G039082P01AtanH3 : Rat := ((563932837271071646336406359903426161673555458735 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G039082P01AtanH4 : Rat := ((829187045719927198514447 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G039082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P01AtanP1 : Rat := ((216606140570039899561 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G039082P01AtanP2 : Rat := ((46918220132647884904737296171514967992721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G039082P01AtanP3 : Rat := ((10162774585348403820374901845824171531827946090718808619095481 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G039082P01AtanP4 : Rat := ((2201319380415605310585748377661026647765982794107928864667274690376109095908983841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G039082P01AtanP5 : Rat := ((476819295153855740603274496779735425889639482734798571755898667610730165669329383467319404721211993801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G039082P01AtanP6 : Rat := ((103281987272603421207167300523274784515244074461065012114202804065602011661308301625453284493696313492124532292510594621361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G039082P01AtanH6_exact : hsum (-q11EdgeS005G039082P01AtanDown ^ 2) 6 0 = q11EdgeS005G039082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge8 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (-216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082P01AtanH5_exact : hsum (-q11EdgeS005G039082P01AtanDown ^ 2) 5 1 = q11EdgeS005G039082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge8 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (-216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-216606140570039899561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH6)) = q11EdgeS005G039082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P01AtanDown ^ 2) 5 0 q11EdgeS005G039082P01AtanH6 q11EdgeS005G039082P01AtanH5 q11EdgeS005G039082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8d82b32d8485603c : q11EdgeS005G039082P01AtanH4 = N3.frac (829187045719927198514447) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanH4_exact : hsum (-q11EdgeS005G039082P01AtanDown ^ 2) 4 2 = q11EdgeS005G039082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge8 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (-216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P01AtanH4 = N3.frac (829187045719927198514447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8d82b32d8485603c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-216606140570039899561 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-216606140570039899561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH5) = N3.frac (-216606140570039899561) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-216606140570039899561 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829187045719927198514447 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH5)) = N3.frac (829187045719927198514447) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829187045719927198514447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829187045719927198514447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH5)) = q11EdgeS005G039082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P01AtanDown ^ 2) 4 1 q11EdgeS005G039082P01AtanH5 q11EdgeS005G039082P01AtanH4 q11EdgeS005G039082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5734ff999f16f8e4 : q11EdgeS005G039082P01AtanH3 = N3.frac (563932837271071646336406359903426161673555458735) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanH3_exact : hsum (-q11EdgeS005G039082P01AtanDown ^ 2) 3 3 = q11EdgeS005G039082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge8 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (-216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P01AtanH3 = N3.frac (563932837271071646336406359903426161673555458735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5734ff999f16f8e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P01AtanH4 = N3.frac (829187045719927198514447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8d82b32d8485603c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-216606140570039899561 : Int) * (829187045719927198514447 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-179607005784066651810697714081987476287457767 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH4) = N3.frac (-179607005784066651810697714081987476287457767) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-179607005784066651810697714081987476287457767 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563932837271071646336406359903426161673555458735 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH4)) = N3.frac (563932837271071646336406359903426161673555458735) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563932837271071646336406359903426161673555458735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563932837271071646336406359903426161673555458735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH4)) = q11EdgeS005G039082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P01AtanDown ^ 2) 3 2 q11EdgeS005G039082P01AtanH4 q11EdgeS005G039082P01AtanH3 q11EdgeS005G039082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8faf95550f76decc : q11EdgeS005G039082P01AtanH2 = N3.frac (298321132068256298138800235476380805365927880082866412999141517042730333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanH2_exact : hsum (-q11EdgeS005G039082P01AtanDown ^ 2) 2 4 = q11EdgeS005G039082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge8 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (-216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P01AtanH2 = N3.frac (298321132068256298138800235476380805365927880082866412999141517042730333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8faf95550f76decc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P01AtanH3 = N3.frac (563932837271071646336406359903426161673555458735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5734ff999f16f8e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-216606140570039899561 : Int) * (563932837271071646336406359903426161673555458735 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-122151315421999180893525561698571908672155454852690934267062680115335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH3) = N3.frac (-122151315421999180893525561698571908672155454852690934267062680115335) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-122151315421999180893525561698571908672155454852690934267062680115335 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298321132068256298138800235476380805365927880082866412999141517042730333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH3)) = N3.frac (298321132068256298138800235476380805365927880082866412999141517042730333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298321132068256298138800235476380805365927880082866412999141517042730333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298321132068256298138800235476380805365927880082866412999141517042730333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH3)) = q11EdgeS005G039082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P01AtanDown ^ 2) 2 3 q11EdgeS005G039082P01AtanH3 q11EdgeS005G039082P01AtanH2 q11EdgeS005G039082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aa2974e0b9b80e1f : q11EdgeS005G039082P01AtanH1 = N3.frac (37579806653593512712809228982180231151342731726044787519286478814325585411980154541500655424667) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanH1_exact : hsum (-q11EdgeS005G039082P01AtanDown ^ 2) 1 5 = q11EdgeS005G039082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge8 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (-216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P01AtanH1 = N3.frac (37579806653593512712809228982180231151342731726044787519286478814325585411980154541500655424667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aa2974e0b9b80e1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P01AtanH2 = N3.frac (298321132068256298138800235476380805365927880082866412999141517042730333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8faf95550f76decc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-216606140570039899561 : Int) * (298321132068256298138800235476380805365927880082866412999141517042730333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-64618189067790161431647339625077264888404188901714392469396689743381007646307788768528083813 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH2) = N3.frac (-64618189067790161431647339625077264888404188901714392469396689743381007646307788768528083813) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-64618189067790161431647339625077264888404188901714392469396689743381007646307788768528083813 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37579806653593512712809228982180231151342731726044787519286478814325585411980154541500655424667 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH2)) = N3.frac (37579806653593512712809228982180231151342731726044787519286478814325585411980154541500655424667) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37579806653593512712809228982180231151342731726044787519286478814325585411980154541500655424667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37579806653593512712809228982180231151342731726044787519286478814325585411980154541500655424667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH2)) = q11EdgeS005G039082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P01AtanDown ^ 2) 1 4 q11EdgeS005G039082P01AtanH2 q11EdgeS005G039082P01AtanH1 q11EdgeS005G039082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dbdf2c714f48d664 : q11EdgeS005G039082P01AtanH0 = N3.frac (8524856950024076207281080840534614226481425061599628020952477531781519628646831830926366414943545072182312527668948653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanH0_exact : hsum (-q11EdgeS005G039082P01AtanDown ^ 2) 0 6 = q11EdgeS005G039082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge8 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (-216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P01AtanH0 = N3.frac (8524856950024076207281080840534614226481425061599628020952477531781519628646831830926366414943545072182312527668948653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dbdf2c714f48d664
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P01AtanH1 = N3.frac (37579806653593512712809228982180231151342731726044787519286478814325585411980154541500655424667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aa2974e0b9b80e1f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-216606140570039899561 : Int) * (37579806653593512712809228982180231151342731726044787519286478814325585411980154541500655424667 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8140016882603197128098781152737138181155974160545273075074758575444492493032842108035620879969471279872846481871187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH1) = N3.frac (-8140016882603197128098781152737138181155974160545273075074758575444492493032842108035620879969471279872846481871187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8140016882603197128098781152737138181155974160545273075074758575444492493032842108035620879969471279872846481871187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524856950024076207281080840534614226481425061599628020952477531781519628646831830926366414943545072182312527668948653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH1)) = N3.frac (8524856950024076207281080840534614226481425061599628020952477531781519628646831830926366414943545072182312527668948653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8524856950024076207281080840534614226481425061599628020952477531781519628646831830926366414943545072182312527668948653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524856950024076207281080840534614226481425061599628020952477531781519628646831830926366414943545072182312527668948653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P01AtanDown ^ 2)) * q11EdgeS005G039082P01AtanH1)) = q11EdgeS005G039082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P01AtanDown ^ 2) 0 5 q11EdgeS005G039082P01AtanH1 q11EdgeS005G039082P01AtanH0 q11EdgeS005G039082P01AtanH1_exact hBridge33
theorem q11EdgeS005G039082P01AtanP0_exact : (q11EdgeS005G039082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G039082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_76b8a5cfc8876da4 : q11EdgeS005G039082P01AtanP1 = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanP1_exact : (q11EdgeS005G039082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G039082P01AtanP1 = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_76b8a5cfc8876da4
  have hBridge2 : q11EdgeS005G039082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge10 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (216606140570039899561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P01AtanP0 * (q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216606140570039899561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (216606140570039899561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P01AtanP0 * (q11EdgeS005G039082P01AtanDown ^ 2)) = q11EdgeS005G039082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01AtanDown ^ 2) 0 q11EdgeS005G039082P01AtanP0 q11EdgeS005G039082P01AtanP1 q11EdgeS005G039082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df7513b46240f6f2 : q11EdgeS005G039082P01AtanP2 = N3.frac (46918220132647884904737296171514967992721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanP2_exact : (q11EdgeS005G039082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G039082P01AtanP2 = N3.frac (46918220132647884904737296171514967992721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_df7513b46240f6f2
  have hBridge2 : q11EdgeS005G039082P01AtanP1 = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_76b8a5cfc8876da4
  have hBridge3 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge10 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216606140570039899561 : Int) * (216606140570039899561 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (46918220132647884904737296171514967992721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P01AtanP1 * (q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (46918220132647884904737296171514967992721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46918220132647884904737296171514967992721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (46918220132647884904737296171514967992721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P01AtanP1 * (q11EdgeS005G039082P01AtanDown ^ 2)) = q11EdgeS005G039082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01AtanDown ^ 2) 1 q11EdgeS005G039082P01AtanP1 q11EdgeS005G039082P01AtanP2 q11EdgeS005G039082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b051fa7ec865c541 : q11EdgeS005G039082P01AtanP3 = N3.frac (10162774585348403820374901845824171531827946090718808619095481) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanP3_exact : (q11EdgeS005G039082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G039082P01AtanP3 = N3.frac (10162774585348403820374901845824171531827946090718808619095481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b051fa7ec865c541
  have hBridge2 : q11EdgeS005G039082P01AtanP2 = N3.frac (46918220132647884904737296171514967992721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_df7513b46240f6f2
  have hBridge3 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge10 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46918220132647884904737296171514967992721 : Int) * (216606140570039899561 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (10162774585348403820374901845824171531827946090718808619095481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P01AtanP2 * (q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (10162774585348403820374901845824171531827946090718808619095481) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10162774585348403820374901845824171531827946090718808619095481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (10162774585348403820374901845824171531827946090718808619095481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P01AtanP2 * (q11EdgeS005G039082P01AtanDown ^ 2)) = q11EdgeS005G039082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01AtanDown ^ 2) 2 q11EdgeS005G039082P01AtanP2 q11EdgeS005G039082P01AtanP3 q11EdgeS005G039082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_66cd9fd666f9aa73 : q11EdgeS005G039082P01AtanP4 = N3.frac (2201319380415605310585748377661026647765982794107928864667274690376109095908983841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanP4_exact : (q11EdgeS005G039082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G039082P01AtanP4 = N3.frac (2201319380415605310585748377661026647765982794107928864667274690376109095908983841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_66cd9fd666f9aa73
  have hBridge2 : q11EdgeS005G039082P01AtanP3 = N3.frac (10162774585348403820374901845824171531827946090718808619095481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b051fa7ec865c541
  have hBridge3 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge10 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10162774585348403820374901845824171531827946090718808619095481 : Int) * (216606140570039899561 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2201319380415605310585748377661026647765982794107928864667274690376109095908983841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P01AtanP3 * (q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (2201319380415605310585748377661026647765982794107928864667274690376109095908983841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2201319380415605310585748377661026647765982794107928864667274690376109095908983841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2201319380415605310585748377661026647765982794107928864667274690376109095908983841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P01AtanP3 * (q11EdgeS005G039082P01AtanDown ^ 2)) = q11EdgeS005G039082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01AtanDown ^ 2) 3 q11EdgeS005G039082P01AtanP3 q11EdgeS005G039082P01AtanP4 q11EdgeS005G039082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e40763ebb4c88f4 : q11EdgeS005G039082P01AtanP5 = N3.frac (476819295153855740603274496779735425889639482734798571755898667610730165669329383467319404721211993801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanP5_exact : (q11EdgeS005G039082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G039082P01AtanP5 = N3.frac (476819295153855740603274496779735425889639482734798571755898667610730165669329383467319404721211993801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0e40763ebb4c88f4
  have hBridge2 : q11EdgeS005G039082P01AtanP4 = N3.frac (2201319380415605310585748377661026647765982794107928864667274690376109095908983841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_66cd9fd666f9aa73
  have hBridge3 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge10 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2201319380415605310585748377661026647765982794107928864667274690376109095908983841 : Int) * (216606140570039899561 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (476819295153855740603274496779735425889639482734798571755898667610730165669329383467319404721211993801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P01AtanP4 * (q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (476819295153855740603274496779735425889639482734798571755898667610730165669329383467319404721211993801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476819295153855740603274496779735425889639482734798571755898667610730165669329383467319404721211993801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (476819295153855740603274496779735425889639482734798571755898667610730165669329383467319404721211993801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P01AtanP4 * (q11EdgeS005G039082P01AtanDown ^ 2)) = q11EdgeS005G039082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01AtanDown ^ 2) 4 q11EdgeS005G039082P01AtanP4 q11EdgeS005G039082P01AtanP5 q11EdgeS005G039082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_15473216cd0d3764 : q11EdgeS005G039082P01AtanP6 = N3.frac (103281987272603421207167300523274784515244074461065012114202804065602011661308301625453284493696313492124532292510594621361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanP6_exact : (q11EdgeS005G039082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G039082P01AtanP6 = N3.frac (103281987272603421207167300523274784515244074461065012114202804065602011661308301625453284493696313492124532292510594621361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_15473216cd0d3764
  have hBridge2 : q11EdgeS005G039082P01AtanP5 = N3.frac (476819295153855740603274496779735425889639482734798571755898667610730165669329383467319404721211993801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0e40763ebb4c88f4
  have hBridge3 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14717545331 : Int) * (14717545331 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (216606140570039899561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P01AtanDown ^ 2) = (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanDown) := pow_two q11EdgeS005G039082P01AtanDown
  have hBridge10 : (q11EdgeS005G039082P01AtanDown ^ 2) = N3.frac (216606140570039899561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476819295153855740603274496779735425889639482734798571755898667610730165669329383467319404721211993801 : Int) * (216606140570039899561 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (103281987272603421207167300523274784515244074461065012114202804065602011661308301625453284493696313492124532292510594621361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P01AtanP5 * (q11EdgeS005G039082P01AtanDown ^ 2)) = N3.frac (103281987272603421207167300523274784515244074461065012114202804065602011661308301625453284493696313492124532292510594621361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103281987272603421207167300523274784515244074461065012114202804065602011661308301625453284493696313492124532292510594621361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (103281987272603421207167300523274784515244074461065012114202804065602011661308301625453284493696313492124532292510594621361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P01AtanP5 * (q11EdgeS005G039082P01AtanDown ^ 2)) = q11EdgeS005G039082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P01AtanDown ^ 2) 5 q11EdgeS005G039082P01AtanP5 q11EdgeS005G039082P01AtanP6 q11EdgeS005G039082P01AtanP5_exact hBridge19
def q11EdgeS005G039082P01AtanSeries : QI := ⟨((123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509 : Rat) / (45045 * 2 ^ 494)), ((123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G039082P01AtanShifted : QI := ⟨((123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509 : Rat) / (45045 * 2 ^ 494)), ((123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G039082P01AtanPositive : QI := ⟨((66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313 : Rat) / (859165191650390625 * 2 ^ 494)), ((66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G039082P01AtanValue : QI := ⟨((-1668294803819 : Rat) / 1099511627776), ((-1668294803817 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_71c4f4f01f91dd4b : q11EdgeS005G039082P01AtanSeries.lo = N3.frac (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db77388e48d1e87b : q11EdgeS005G039082P01AtanSeries.hi = N3.frac (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanSeries_exact : atser q11EdgeS005G039082P01AtanRatio = q11EdgeS005G039082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082P01AtanRatio q11EdgeS005G039082P01AtanDown q11EdgeS005G039082P01AtanUp q11EdgeS005G039082P01AtanH0 q11EdgeS005G039082P01AtanP6 q11EdgeS005G039082P01AtanSeries
    q11EdgeS005G039082P01AtanDown_exact q11EdgeS005G039082P01AtanUp_exact q11EdgeS005G039082P01AtanH0_exact q11EdgeS005G039082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P01AtanDown = N3.frac (14717545331) (274877906944) := by simp only [q11EdgeS005G039082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P01AtanUp = N3.frac (58870181325) (1099511627776) := by simp only [q11EdgeS005G039082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P01AtanH0 = N3.frac (8524856950024076207281080840534614226481425061599628020952477531781519628646831830926366414943545072182312527668948653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dbdf2c714f48d664
  have hBridge7 : q11EdgeS005G039082P01AtanP6 = N3.frac (103281987272603421207167300523274784515244074461065012114202804065602011661308301625453284493696313492124532292510594621361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_15473216cd0d3764
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (14717545331 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14717545331 : Int) * (8524856950024076207281080840534614226481425061599628020952477531781519628646831830926366414943545072182312527668948653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (125464968602269743122057859529243767152837873973571992771105905870753508322676033661192525435047580405684851722376943561638889143 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanH0) = N3.frac (125464968602269743122057859529243767152837873973571992771105905870753508322676033661192525435047580405684851722376943561638889143) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14717545331 : Int) * (103281987272603421207167300523274784515244074461065012114202804065602011661308301625453284493696313492124532292510594621361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1520057329560305906002171487552196661672361526409863710328843917762808704430095547939229697958814877567929715512198028137645298415491 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanP6) = N3.frac (1520057329560305906002171487552196661672361526409863710328843917762808704430095547939229697958814877567929715512198028137645298415491) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1520057329560305906002171487552196661672361526409863710328843917762808704430095547939229697958814877567929715512198028137645298415491 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1520057329560305906002171487552196661672361526409863710328843917762808704430095547939229697958814877567929715512198028137645298415491 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanP6) / (13 : Rat)) = N3.frac (1520057329560305906002171487552196661672361526409863710328843917762808704430095547939229697958814877567929715512198028137645298415491) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((125464968602269743122057859529243767152837873973571992771105905870753508322676033661192525435047580405684851722376943561638889143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1520057329560305906002171487552196661672361526409863710328843917762808704430095547939229697958814877567929715512198028137645298415491 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanH0) - ((q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanP6) / (13 : Rat))) = N3.frac (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((125464968602269743122057859529243767152837873973571992771105905870753508322676033661192525435047580405684851722376943561638889143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1520057329560305906002171487552196661672361526409863710328843917762808704430095547939229697958814877567929715512198028137645298415491 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (123238245000343420229557132280325040738008620528968629197940370345539526027967722070624165986768531573481426114707808494917022709437238605672603184602139 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanH0) + ((q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanP6) / (13 : Rat))) = N3.frac (123238245000343420229557132280325040738008620528968629197940370345539526027967722070624165986768531573481426114707808494917022709437238605672603184602139) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((58870181325 : Int) * 274877906944 - (14717545331 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P01AtanUp - q11EdgeS005G039082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((123238245000343420229557132280325040738008620528968629197940370345539526027967722070624165986768531573481426114707808494917022709437238605672603184602139 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanH0) + ((q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P01AtanUp - q11EdgeS005G039082P01AtanDown)) = N3.frac (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082P01AtanSeries.lo = N3.frac (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71c4f4f01f91dd4b
  have hBridge52 : q11EdgeS005G039082P01AtanSeries.hi = N3.frac (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db77388e48d1e87b
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanH0) - ((q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanP6) / (13 : Rat))) = q11EdgeS005G039082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanH0) + ((q11EdgeS005G039082P01AtanDown * q11EdgeS005G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P01AtanUp - q11EdgeS005G039082P01AtanDown)) = q11EdgeS005G039082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_811c3200c75c60db : q11EdgeS005G039082P01AtanShifted.lo = N3.frac (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8aae4053710d4bde : q11EdgeS005G039082P01AtanShifted.hi = N3.frac (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanShifted_exact : atanS q11EdgeS005G039082P01AtanReduced = q11EdgeS005G039082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082P01AtanReduced q11EdgeS005G039082P01AtanRatio q11EdgeS005G039082P01AtanIndex q11EdgeS005G039082P01AtanSeries q11EdgeS005G039082P01AtanShifted
    q11EdgeS005G039082P01AtanIndex_exact q11EdgeS005G039082P01AtanRatio_exact q11EdgeS005G039082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P01AtanSeries.lo = N3.frac (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71c4f4f01f91dd4b
  have hBridge5 : q11EdgeS005G039082P01AtanSeries.hi = N3.frac (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db77388e48d1e87b
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082P01AtanSeries.lo) = N3.frac (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082P01AtanSeries.hi) = N3.frac (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082P01AtanShifted.lo = N3.frac (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_811c3200c75c60db
  have hBridge17 : q11EdgeS005G039082P01AtanShifted.hi = N3.frac (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8aae4053710d4bde
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082P01AtanSeries.lo) = q11EdgeS005G039082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082P01AtanSeries.hi) = q11EdgeS005G039082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_488c3aea55b7ac65 : q11EdgeS005G039082P01AtanPositive.lo = N3.frac (66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed9a88e8db002075 : q11EdgeS005G039082P01AtanPositive.hi = N3.frac (66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P01AtanPositive_exact : atanP q11EdgeS005G039082P01AtanMagnitude = q11EdgeS005G039082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082P01AtanMagnitude q11EdgeS005G039082P01AtanReduced q11EdgeS005G039082P01AtanShifted q11EdgeS005G039082P01AtanPositive
    q11EdgeS005G039082P01AtanReduced_exact q11EdgeS005G039082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P01AtanMagnitude = N3.frac (8712609204671371421940737) (466491550185075000000000) := by simp only [q11EdgeS005G039082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (466491550185075000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 466491550185075000000000 < (8712609204671371421940737 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082P01AtanShifted.lo = N3.frac (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_811c3200c75c60db
  have hBridge24 : q11EdgeS005G039082P01AtanShifted.hi = N3.frac (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8aae4053710d4bde
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (123238245002438809051054451472951875357292791040966054803838625835163828493381603461540518591967141229763120822591619553205295348478266838015703804091419 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P01AtanShifted.hi) = N3.frac (66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (123238245000343409695559838427405112142960211792245763808474992325184013449079371974359844286206384354619619260120706949164094209904903611790685165249509 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P01AtanShifted.lo) = N3.frac (66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082P01AtanPositive.lo = N3.frac (66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_488c3aea55b7ac65
  have hBridge46 : q11EdgeS005G039082P01AtanPositive.hi = N3.frac (66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed9a88e8db002075
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P01AtanShifted.hi) = q11EdgeS005G039082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P01AtanShifted.lo) = q11EdgeS005G039082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082P01AtanValue_exact : atanI q11EdgeS005G039082P01AtanArgument = q11EdgeS005G039082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082P01AtanArgument q11EdgeS005G039082P01AtanMagnitude q11EdgeS005G039082P01AtanPositive q11EdgeS005G039082P01AtanValue
    q11EdgeS005G039082P01AtanMagnitude_exact q11EdgeS005G039082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P01AtanArgument = N3.frac (-8712609204671371421940737) (466491550185075000000000) := by simp only [q11EdgeS005G039082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (466491550185075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-8712609204671371421940737 : Int) * 1 < (0 : Int) * 466491550185075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G039082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P01AtanPositive.lo = N3.frac (66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_488c3aea55b7ac65
  have hBridge10 : q11EdgeS005G039082P01AtanPositive.hi = N3.frac (66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed9a88e8db002075
  have hBridge11 : (-q11EdgeS005G039082P01AtanPositive.hi) = N3.frac (-66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-1668294803819 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (-66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6008270719759174228270501322542525815658175326444983621120971362498426352283946430280975436080782587747834226117021601582506373756646487534002803413773533912324112384 rfl
  have hInt14 : (-66675687463457283699497910147596438510661898623133758519349520493368638738488349621923709266476901692984907965026768285974889570056211006614412315432944268907691572591 : Int) * 1099511627776 < ((-1668294803819 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37935217858048285166287013432467841760106075716162399344644880276978095514946160556693770942823903612531667058996653813519198021391335016097822502186226466087675887615 rfl
  have hBridge15 : (rdn (-q11EdgeS005G039082P01AtanPositive.hi)) = N3.frac (-1668294803819) 1099511627776 := root129_rdn_cert (-1668294803819 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G039082P01AtanPositive.lo) = N3.frac (-66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1668294803817 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (-66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6008491875275985492363556792296913023689416823849161438000754400730168256071838553919226507401713379229591995024470708898966008934105329253723198308615021703947354111 rfl
  have hInt19 : (-66675687463417317128319204266186077757605191920011472127268359426640178715667305560275157179568104885864832558433016327827320472089860402476201258994429893921270727313 : Int) * 1099511627776 ≤ (-1668294803817 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37934996702531473902193957962713454552074834218758221527765097238746353611158268433055519871502972821049909290089204706202738386213876174378102107291384978296052645888 rfl
  have hBridge20 : (rup (-q11EdgeS005G039082P01AtanPositive.lo)) = N3.frac (-1668294803817) 1099511627776 := root129_rup_cert (-1668294803817 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P01AtanValue.lo = N3.frac (-1668294803819) (1099511627776) := by simp only [q11EdgeS005G039082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G039082P01AtanValue.hi = N3.frac (-1668294803817) (1099511627776) := by simp only [q11EdgeS005G039082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1668294803819 : Int) * 1099511627776 = (-1668294803819 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G039082P01AtanPositive.hi)) = q11EdgeS005G039082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1668294803817 : Int) * 1099511627776 = (-1668294803817 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G039082P01AtanPositive.lo)) = q11EdgeS005G039082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G039082P01 : EV := ⟨⟨((450679469165 : Rat) / 549755813888), ((225339734583 : Rat) / 274877906944)⟩, ⟨((-707291784947 : Rat) / 1099511627776), ((-353645892473 : Rat) / 549755813888)⟩, ⟨((-1668294803819 : Rat) / 1099511627776), ((-1668294803817 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G039082P01AtU_exact : edge q11EdgeS005G039082P01U q11EdgeS005G039082Y = q11EdgeS005G039082P01 := by
  refine q11Edge082_exact q11EdgeS005G039082P01U q11EdgeS005G039082Y q11EdgeS005G039082P01LogArgument q11EdgeS005G039082P01AtanArgument q11EdgeS005G039082P01LogValue q11EdgeS005G039082P01AtanValue q11EdgeS005G039082P01
    q11EdgeS005G039082P01LogArgument_exact q11EdgeS005G039082P01AtanArgument_exact q11EdgeS005G039082P01LogValue_exact q11EdgeS005G039082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P01U = N3.frac (-8712609204671371421940737) (16601296086579153507122500) := by simp only [q11EdgeS005G039082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-8712609204671371421940737 : Int) * 1 < (0 : Int) * 16601296086579153507122500 := by decide +kernel
  have hBridge19 : q11EdgeS005G039082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082P01LogValue.lo = N3.frac (-707291784947) (549755813888) := by simp only [q11EdgeS005G039082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082P01LogValue.hi = N3.frac (-353645892473) (274877906944) := by simp only [q11EdgeS005G039082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-707291784947 : Int) * (1099511627776 : Int) = (-707291784947 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.lo) = N3.frac (-707291784947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-353645892473 : Int) * (549755813888 : Int) = (-353645892473 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.hi) = N3.frac (-353645892473) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082P01AtanValue.lo = N3.frac (-1668294803819) (1099511627776) := by simp only [q11EdgeS005G039082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082P01AtanValue.hi = N3.frac (-1668294803817) (1099511627776) := by simp only [q11EdgeS005G039082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-353645892473 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-903401706361 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.hi) - (1 : Rat)) = N3.frac (-903401706361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-8712609204671371421940737 : Int) * (-903401706361 : Int) * (9126659041672991850042219592417280000 : Int) = (7870986022356672034827272720017928057 : Int) * 16601296086579153507122500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.hi) - (1 : Rat))) = N3.frac (7870986022356672034827272720017928057) (9126659041672991850042219592417280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (-1668294803819 : Int) * (57041619010456199062763872452608 : Int) = (-2432016966247596532083754453125 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082P01AtanValue.lo) = N3.frac (-2432016966247596532083754453125) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((7870986022356672034827272720017928057 : Int) * 57041619010456199062763872452608 + (-2432016966247596532083754453125 : Int) * 9126659041672991850042219592417280000) * (9126659041672991850042219592417280000 : Int) = (7481863307757056589693872007517928057 : Int) * 9126659041672991850042219592417280000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P01AtanValue.lo)) = N3.frac (7481863307757056589693872007517928057) (9126659041672991850042219592417280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-707291784947 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1806803412723 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1806803412723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16601296086579153507122500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (18253318083345983700084439184834560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-8712609204671371421940737 : Int) * (-1806803412723 : Int) * (18253318083345983700084439184834560000 : Int) = (15741972044722056678859216811457796851 : Int) * 16601296086579153507122500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.lo) - (1 : Rat))) = N3.frac (15741972044722056678859216811457796851) (18253318083345983700084439184834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (-1668294803817 : Int) * (57041619010456199062763872452608 : Int) = (-2432016966244680959895097734375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082P01AtanValue.hi) = N3.frac (-2432016966244680959895097734375) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18253318083345983700084439184834560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (18253318083345983700084439184834560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((15741972044722056678859216811457796851 : Int) * 57041619010456199062763872452608 + (-2432016966244680959895097734375 : Int) * 18253318083345983700084439184834560000) * (18253318083345983700084439184834560000 : Int) = (14963726615523758771692785536457796851 : Int) * 18253318083345983700084439184834560000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P01AtanValue.hi)) = N3.frac (14963726615523758771692785536457796851) (18253318083345983700084439184834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9126659041672991850042219592417280000 : Nat) := by decide +kernel
  have hInt79 : (901358938330 : Int) * 9126659041672991850042219592417280000 ≤ (7481863307757056589693872007517928057 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (7481863307757056589693872007517928057 : Int) * 1099511627776 < ((901358938330 : Int)+1) * 9126659041672991850042219592417280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P01AtanValue.lo))) = N3.frac (901358938330) 1099511627776 := root129_rdn_cert (901358938330 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (18253318083345983700084439184834560000 : Nat) := by decide +kernel
  have hInt83 : ((901358938332 : Int)-1) * 18253318083345983700084439184834560000 < (14963726615523758771692785536457796851 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (14963726615523758771692785536457796851 : Int) * 1099511627776 ≤ (901358938332 : Int) * 18253318083345983700084439184834560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P01AtanValue.hi))) = N3.frac (901358938332) 1099511627776 := root129_rup_cert (901358938332 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082P01.g.lo = N3.frac (450679469165) (549755813888) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (901358938330 : Int) * 549755813888 = (450679469165 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P01AtanValue.lo))) = q11EdgeS005G039082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082P01.g.hi = N3.frac (225339734583) (274877906944) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (901358938332 : Int) * 274877906944 = (225339734583 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P01AtanValue.hi))) = q11EdgeS005G039082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082P01.l.lo = N3.frac (-707291784947) (1099511627776) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-707291784947 : Int) * 1099511627776 = (-707291784947 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.lo) = q11EdgeS005G039082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082P01.l.hi = N3.frac (-353645892473) (549755813888) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-353645892473 : Int) * 549755813888 = (-353645892473 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P01LogValue.hi) = q11EdgeS005G039082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082P01.a.lo = N3.frac (-1668294803819) (1099511627776) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1668294803819 : Int) * 1099511627776 = (-1668294803819 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082P01AtanValue.lo = q11EdgeS005G039082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082P01.a.hi = N3.frac (-1668294803817) (1099511627776) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1668294803817 : Int) * 1099511627776 = (-1668294803817 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082P01AtanValue.hi = q11EdgeS005G039082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082P01_exact : edge (q11EdgeS005G039082X - pinnedEdge 1) q11EdgeS005G039082Y = q11EdgeS005G039082P01 := by
  rw [q11EdgeS005G039082P01U_exact]
  exact q11EdgeS005G039082P01AtU_exact

end Li2Lean.P0.Q11Data
end
