/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G025.Coordinates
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

def q11EdgeS005G025082E2U : Rat := ((-75778711111303948956919 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082E2LogArgument : Rat := ((6691271652562540006225124256222430148117972561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082E2AtanArgument : Rat := ((-75778711111303948956919 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082E2U_exact : q11EdgeS005G025082X - 2 = q11EdgeS005G025082E2U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 1 - (2 : Int) * 41187662129710700845000) * (41187662129710700845000 : Int) = (-75778711111303948956919 : Int) * 41187662129710700845000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X - (2 : Rat)) = N3.frac (-75778711111303948956919) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082E2U = N3.frac (-75778711111303948956919) (41187662129710700845000) := by simp only [q11EdgeS005G025082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-75778711111303948956919 : Int) * 41187662129710700845000 = (-75778711111303948956919 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X - (2 : Rat)) = q11EdgeS005G025082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082E2LogArgument_exact : q11EdgeS005G025082E2U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082E2LogArgument := by
  have hBridge1 : q11EdgeS005G025082E2U = N3.frac (-75778711111303948956919) (41187662129710700845000) := by simp only [q11EdgeS005G025082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75778711111303948956919 : Int) * (-75778711111303948956919 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (5742413057690460574718801756222430148117972561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E2U * q11EdgeS005G025082E2U) = N3.frac (5742413057690460574718801756222430148117972561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2U ^ 2) = (q11EdgeS005G025082E2U * q11EdgeS005G025082E2U) := pow_two q11EdgeS005G025082E2U
  have hBridge8 : (q11EdgeS005G025082E2U ^ 2) = N3.frac (5742413057690460574718801756222430148117972561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6160709682730000000 : Int) * (6160709682730000000 : Int) * (67856940468448201007952587748043348561 : Int) = (37954343794883177260252900000000000000 : Int) * 8237532425942140169 * 8237532425942140169 := by decide +kernel
  have hBridge14 : (q11EdgeS005G025082Y * q11EdgeS005G025082Y) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G025082Y ^ 2) = (q11EdgeS005G025082Y * q11EdgeS005G025082Y) := pow_two q11EdgeS005G025082Y
  have hBridge16 : (q11EdgeS005G025082Y ^ 2) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := hBridge15.trans hBridge14
  have hInt17 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((5742413057690460574718801756222430148117972561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (6691271652562540006225124256222430148117972561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082E2U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (6691271652562540006225124256222430148117972561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082E2LogArgument = N3.frac (6691271652562540006225124256222430148117972561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6691271652562540006225124256222430148117972561 : Int) * 1696423511711205025198814693701083714025000000 = (6691271652562540006225124256222430148117972561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082E2U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082E2AtanArgument_exact : q11EdgeS005G025082E2U / q11EdgeS005G025082Y = q11EdgeS005G025082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G025082E2U = N3.frac (-75778711111303948956919) (41187662129710700845000) := by simp only [q11EdgeS005G025082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75778711111303948956919 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (-75778711111303948956919 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E2U / q11EdgeS005G025082Y) = N3.frac (-75778711111303948956919) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082E2AtanArgument = N3.frac (-75778711111303948956919) (30803548413650000000000) := by simp only [q11EdgeS005G025082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-75778711111303948956919 : Int) * 30803548413650000000000 = (-75778711111303948956919 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082E2U / q11EdgeS005G025082Y) = q11EdgeS005G025082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082E2LogK : Int := 2
def q11EdgeS005G025082E2LogDown : Rat := ((1084212010711 : Rat) / 1099511627776)
def q11EdgeS005G025082E2LogUp : Rat := ((135526501339 : Rat) / 137438953472)
def q11EdgeS005G025082E2LogY : Rat := ((-15299617065 : Rat) / 2183723638487)
theorem q11EdgeS005G025082E2LogK_exact : logRed q11EdgeS005G025082E2LogArgument = q11EdgeS005G025082E2LogK := by
  have hBridge1 : q11EdgeS005G025082E2LogArgument = N3.frac (6691271652562540006225124256222430148117972561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (56343332720176640895467535469311133413125041 : Int) * 6691271652562540006225124256222430148117972561 + (-222237278862707954347556794365083718464240164 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082E2LogArgument.num = (6691271652562540006225124256222430148117972561 : Int) ∧ q11EdgeS005G025082E2LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (56343332720176640895467535469311133413125041) (-222237278862707954347556794365083718464240164) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 6691271652562540006225124256222430148117972561 := by decide +kernel
  have hInt6 : (6691271652562540006225124256222430148117972561 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6691271652562540006225124256222430148117972561 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 150 ≤ 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hInt9 : (1696423511711205025198814693701083714025000000 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1696423511711205025198814693701083714025000000 = 150 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6785694046844820100795258774804334856100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6691271652562540006225124256222430148117972561 : Int) * 1 * (6785694046844820100795258774804334856100000000 : Int) = (6691271652562540006225124256222430148117972561 : Int) * 1696423511711205025198814693701083714025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082E2LogArgument / pow2z (2 : Int)) = N3.frac (6691271652562540006225124256222430148117972561) (6785694046844820100795258774804334856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6785694046844820100795258774804334856100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (6691271652562540006225124256222430148117972561 : Int) * 3 ≤ (4 : Int) * 6785694046844820100795258774804334856100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G025082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (6785694046844820100795258774804334856100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 6785694046844820100795258774804334856100000000 ≤ (6691271652562540006225124256222430148117972561 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G025082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (152 : Int) - 150 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6691271652562540006225124256222430148117972561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G025082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G025082E2LogDown_exact : rdn (q11EdgeS005G025082E2LogArgument / pow2z q11EdgeS005G025082E2LogK) = q11EdgeS005G025082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G025082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G025082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E2LogArgument = N3.frac (6691271652562540006225124256222430148117972561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6785694046844820100795258774804334856100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6691271652562540006225124256222430148117972561 : Int) * 1 * (6785694046844820100795258774804334856100000000 : Int) = (6691271652562540006225124256222430148117972561 : Int) * 1696423511711205025198814693701083714025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E2LogArgument / pow2z q11EdgeS005G025082E2LogK) = N3.frac (6691271652562540006225124256222430148117972561) (6785694046844820100795258774804334856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6785694046844820100795258774804334856100000000 : Nat) := by decide +kernel
  have hInt17 : (1084212010711 : Int) * 6785694046844820100795258774804334856100000000 ≤ (6691271652562540006225124256222430148117972561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6691271652562540006225124256222430148117972561 : Int) * 1099511627776 < ((1084212010711 : Int)+1) * 6785694046844820100795258774804334856100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082E2LogArgument / pow2z q11EdgeS005G025082E2LogK)) = N3.frac (1084212010711) 1099511627776 := root129_rdn_cert (1084212010711 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082E2LogDown = N3.frac (1084212010711) (1099511627776) := by simp only [q11EdgeS005G025082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1084212010711 : Int) * 1099511627776 = (1084212010711 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082E2LogArgument / pow2z q11EdgeS005G025082E2LogK)) = q11EdgeS005G025082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082E2LogUp_exact : rup (q11EdgeS005G025082E2LogArgument / pow2z q11EdgeS005G025082E2LogK) = q11EdgeS005G025082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G025082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G025082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E2LogArgument = N3.frac (6691271652562540006225124256222430148117972561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6785694046844820100795258774804334856100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6691271652562540006225124256222430148117972561 : Int) * 1 * (6785694046844820100795258774804334856100000000 : Int) = (6691271652562540006225124256222430148117972561 : Int) * 1696423511711205025198814693701083714025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E2LogArgument / pow2z q11EdgeS005G025082E2LogK) = N3.frac (6691271652562540006225124256222430148117972561) (6785694046844820100795258774804334856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6785694046844820100795258774804334856100000000 : Nat) := by decide +kernel
  have hInt17 : ((1084212010712 : Int)-1) * 6785694046844820100795258774804334856100000000 < (6691271652562540006225124256222430148117972561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6691271652562540006225124256222430148117972561 : Int) * 1099511627776 ≤ (1084212010712 : Int) * 6785694046844820100795258774804334856100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082E2LogArgument / pow2z q11EdgeS005G025082E2LogK)) = N3.frac (1084212010712) 1099511627776 := root129_rup_cert (1084212010712 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082E2LogUp = N3.frac (135526501339) (137438953472) := by simp only [q11EdgeS005G025082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1084212010712 : Int) * 137438953472 = (135526501339 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082E2LogArgument / pow2z q11EdgeS005G025082E2LogK)) = q11EdgeS005G025082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082E2LogY_exact : logCoordinate q11EdgeS005G025082E2LogDown = q11EdgeS005G025082E2LogY := by
  have hBridge1 : q11EdgeS005G025082E2LogDown = N3.frac (1084212010711) (1099511627776) := by simp only [q11EdgeS005G025082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1084212010711 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-15299617065 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082E2LogDown - (1 : Rat)) = N3.frac (-15299617065) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1084212010711 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2183723638487 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082E2LogDown + (1 : Rat)) = N3.frac (2183723638487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-15299617065 : Int) * 1099511627776 * (2183723638487 : Int) = (-15299617065 : Int) * 1099511627776 * (2183723638487 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082E2LogDown - (1 : Rat)) / (q11EdgeS005G025082E2LogDown + (1 : Rat))) = N3.frac (-15299617065) (2183723638487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082E2LogDown = ((q11EdgeS005G025082E2LogDown - (1 : Rat)) / (q11EdgeS005G025082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082E2LogDown = N3.frac (-15299617065) (2183723638487) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-15299617065 : Int) * 2183723638487 = (-15299617065 : Int) * 2183723638487 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082E2LogDown = q11EdgeS005G025082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082E2LogH0 : Rat := ((189877971913701040223098439947275558929639762411652443271974291744075750255165068516506564800019131267150892563692178245453148 : Rat) / 189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373)
def q11EdgeS005G025082E2LogH1 : Rat := ((39818502109616119486687025388687225748497210366872363884453143585791144940020929273862198472307492397 : Rat) / 119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551)
def q11EdgeS005G025082E2LogH2 : Rat := ((8350106305755375586790351350432343840031186525854397396175677463083129923168 : Rat) / 41749067663537912401374060725396356256875065418516940372487152169987221116465)
def q11EdgeS005G025082E2LogH3 : Rat := ((250149689131182439254330197784327333373319819598871 : Rat) / 1750980971030761901882907739424724912992621912073197)
def q11EdgeS005G025082E2LogH4 : Rat := ((52457244926696941297068884 : Rat) / 472096243999403284897267731)
def q11EdgeS005G025082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082E2LogP1 : Rat := ((234078282335639214225 : Rat) / 4768648929286901867649169)
def q11EdgeS005G025082E2LogP2 : Rat := ((54792642261203225387889605025575442350625 : Rat) / 22740012610789115608868931680840583285618466390561)
def q11EdgeS005G025082E2LogP3 : Rat := ((12825767585133605645517760122272103468654094125270561937640625 : Rat) / 108439136788410162081491066819211314952922247840303741227239356285681093809)
def q11EdgeS005G025082E2LogP4 : Rat := ((3002233645964193704075017480412168817190239934966582994072508757680142825437890625 : Rat) / 517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721)
def q11EdgeS005G025082E2LogP5 : Rat := ((702757695017562037616375308256280176200543102074549278774308051191466810195321407019651200916494140625 : Rat) / 2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849)
def q11EdgeS005G025082E2LogP6 : Rat := ((164500314147863922139927227104600579811510450061955963898374781660515829410535914592107589173166902109756099451191650390625 : Rat) / 11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481)
theorem q11EdgeS005G025082E2LogH6_exact : hsum (q11EdgeS005G025082E2LogY ^ 2) 6 0 = q11EdgeS005G025082E2LogH6 := by
  have hBridge1 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge8 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082E2LogH5_exact : hsum (q11EdgeS005G025082E2LogY ^ 2) 5 1 = q11EdgeS005G025082E2LogH5 := by
  have hBridge1 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge8 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (234078282335639214225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4768648929286901867649169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH6)) = q11EdgeS005G025082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 5 0 q11EdgeS005G025082E2LogH6 q11EdgeS005G025082E2LogH5 q11EdgeS005G025082E2LogH6_exact hBridge32
theorem q11EdgeS005G025082E2LogH4_exact : hsum (q11EdgeS005G025082E2LogY ^ 2) 4 2 = q11EdgeS005G025082E2LogH4 := by
  have hBridge1 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge8 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E2LogH4 = N3.frac (52457244926696941297068884) (472096243999403284897267731) := by simp only [q11EdgeS005G025082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52455138222155920544140859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (234078282335639214225 : Int) * (1 : Int) * (52455138222155920544140859 : Int) = (234078282335639214225 : Int) * 4768648929286901867649169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH5) = N3.frac (234078282335639214225) (52455138222155920544140859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52455138222155920544140859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (472096243999403284897267731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52455138222155920544140859 + (234078282335639214225 : Int) * 9) * (472096243999403284897267731 : Int) = (52457244926696941297068884 : Int) * 9 * 52455138222155920544140859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH5)) = N3.frac (52457244926696941297068884) (472096243999403284897267731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472096243999403284897267731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (472096243999403284897267731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52457244926696941297068884 : Int) * 472096243999403284897267731 = (52457244926696941297068884 : Int) * 472096243999403284897267731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH5)) = q11EdgeS005G025082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 4 1 q11EdgeS005G025082E2LogH5 q11EdgeS005G025082E2LogH4 q11EdgeS005G025082E2LogH5_exact hBridge32
theorem q11EdgeS005G025082E2LogH3_exact : hsum (q11EdgeS005G025082E2LogY ^ 2) 3 3 = q11EdgeS005G025082E2LogH3 := by
  have hBridge1 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge8 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E2LogH3 = N3.frac (250149689131182439254330197784327333373319819598871) (1750980971030761901882907739424724912992621912073197) := by simp only [q11EdgeS005G025082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E2LogH4 = N3.frac (52457244926696941297068884) (472096243999403284897267731) := by simp only [q11EdgeS005G025082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (472096243999403284897267731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (250140138718680271697558248489246416141803130296171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (234078282335639214225 : Int) * (52457244926696941297068884 : Int) * (250140138718680271697558248489246416141803130296171 : Int) = (1364344643166793824564185011559604502384186100 : Int) * 4768648929286901867649169 * 472096243999403284897267731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH4) = N3.frac (1364344643166793824564185011559604502384186100) (250140138718680271697558248489246416141803130296171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (250140138718680271697558248489246416141803130296171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1750980971030761901882907739424724912992621912073197 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 250140138718680271697558248489246416141803130296171 + (1364344643166793824564185011559604502384186100 : Int) * 7) * (1750980971030761901882907739424724912992621912073197 : Int) = (250149689131182439254330197784327333373319819598871 : Int) * 7 * 250140138718680271697558248489246416141803130296171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH4)) = N3.frac (250149689131182439254330197784327333373319819598871) (1750980971030761901882907739424724912992621912073197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1750980971030761901882907739424724912992621912073197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1750980971030761901882907739424724912992621912073197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (250149689131182439254330197784327333373319819598871 : Int) * 1750980971030761901882907739424724912992621912073197 = (250149689131182439254330197784327333373319819598871 : Int) * 1750980971030761901882907739424724912992621912073197 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH4)) = q11EdgeS005G025082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 3 2 q11EdgeS005G025082E2LogH4 q11EdgeS005G025082E2LogH3 q11EdgeS005G025082E2LogH4_exact hBridge32
theorem q11EdgeS005G025082E2LogH2_exact : hsum (q11EdgeS005G025082E2LogY ^ 2) 2 4 = q11EdgeS005G025082E2LogH2 := by
  have hBridge1 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge8 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E2LogH2 = N3.frac (8350106305755375586790351350432343840031186525854397396175677463083129923168) (41749067663537912401374060725396356256875065418516940372487152169987221116465) := by simp only [q11EdgeS005G025082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E2LogH3 = N3.frac (250149689131182439254330197784327333373319819598871) (1750980971030761901882907739424724912992621912073197) := by simp only [q11EdgeS005G025082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1750980971030761901882907739424724912992621912073197 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8349813532707582480274812145079271251375013083703388074497430433997444223293 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (234078282335639214225 : Int) * (250149689131182439254330197784327333373319819598871 : Int) * (8349813532707582480274812145079271251375013083703388074497430433997444223293 : Int) = (58554609558621303107841070614517731234688430201864335649405817137139975 : Int) * 4768648929286901867649169 * 1750980971030761901882907739424724912992621912073197 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH3) = N3.frac (58554609558621303107841070614517731234688430201864335649405817137139975) (8349813532707582480274812145079271251375013083703388074497430433997444223293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8349813532707582480274812145079271251375013083703388074497430433997444223293 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41749067663537912401374060725396356256875065418516940372487152169987221116465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8349813532707582480274812145079271251375013083703388074497430433997444223293 + (58554609558621303107841070614517731234688430201864335649405817137139975 : Int) * 5) * (41749067663537912401374060725396356256875065418516940372487152169987221116465 : Int) = (8350106305755375586790351350432343840031186525854397396175677463083129923168 : Int) * 5 * 8349813532707582480274812145079271251375013083703388074497430433997444223293 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH3)) = N3.frac (8350106305755375586790351350432343840031186525854397396175677463083129923168) (41749067663537912401374060725396356256875065418516940372487152169987221116465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41749067663537912401374060725396356256875065418516940372487152169987221116465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41749067663537912401374060725396356256875065418516940372487152169987221116465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8350106305755375586790351350432343840031186525854397396175677463083129923168 : Int) * 41749067663537912401374060725396356256875065418516940372487152169987221116465 = (8350106305755375586790351350432343840031186525854397396175677463083129923168 : Int) * 41749067663537912401374060725396356256875065418516940372487152169987221116465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH3)) = q11EdgeS005G025082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 2 3 q11EdgeS005G025082E2LogH3 q11EdgeS005G025082E2LogH2 q11EdgeS005G025082E2LogH3_exact hBridge32
theorem q11EdgeS005G025082E2LogH1_exact : hsum (q11EdgeS005G025082E2LogY ^ 2) 1 5 = q11EdgeS005G025082E2LogH1 := by
  have hBridge1 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge8 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E2LogH1 = N3.frac (39818502109616119486687025388687225748497210366872363884453143585791144940020929273862198472307492397) (119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551) := by simp only [q11EdgeS005G025082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E2LogH2 = N3.frac (8350106305755375586790351350432343840031186525854397396175677463083129923168) (41749067663537912401374060725396356256875065418516940372487152169987221116465) := by simp only [q11EdgeS005G025082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41749067663537912401374060725396356256875065418516940372487152169987221116465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39817329362491296761797757641170042361604983229391031904971339033667410195293310741495813457021893517 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (234078282335639214225 : Int) * (8350106305755375586790351350432343840031186525854397396175677463083129923168 : Int) * (39817329362491296761797757641170042361604983229391031904971339033667410195293310741495813457021893517 : Int) = (390915708274241629755915839061128964075712493777326493934850707911581575872844122128338428532960 : Int) * 4768648929286901867649169 * 41749067663537912401374060725396356256875065418516940372487152169987221116465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH2) = N3.frac (390915708274241629755915839061128964075712493777326493934850707911581575872844122128338428532960) (39817329362491296761797757641170042361604983229391031904971339033667410195293310741495813457021893517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39817329362491296761797757641170042361604983229391031904971339033667410195293310741495813457021893517 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39817329362491296761797757641170042361604983229391031904971339033667410195293310741495813457021893517 + (390915708274241629755915839061128964075712493777326493934850707911581575872844122128338428532960 : Int) * 3) * (119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551 : Int) = (39818502109616119486687025388687225748497210366872363884453143585791144940020929273862198472307492397 : Int) * 3 * 39817329362491296761797757641170042361604983229391031904971339033667410195293310741495813457021893517 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH2)) = N3.frac (39818502109616119486687025388687225748497210366872363884453143585791144940020929273862198472307492397) (119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39818502109616119486687025388687225748497210366872363884453143585791144940020929273862198472307492397 : Int) * 119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551 = (39818502109616119486687025388687225748497210366872363884453143585791144940020929273862198472307492397 : Int) * 119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH2)) = q11EdgeS005G025082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 1 4 q11EdgeS005G025082E2LogH2 q11EdgeS005G025082E2LogH1 q11EdgeS005G025082E2LogH2_exact hBridge32
theorem q11EdgeS005G025082E2LogH0_exact : hsum (q11EdgeS005G025082E2LogY ^ 2) 0 6 = q11EdgeS005G025082E2LogH0 := by
  have hBridge1 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge8 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E2LogH0 = N3.frac (189877971913701040223098439947275558929639762411652443271974291744075750255165068516506564800019131267150892563692178245453148) (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373) := by simp only [q11EdgeS005G025082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E2LogH1 = N3.frac (39818502109616119486687025388687225748497210366872363884453143585791144940020929273862198472307492397) (119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551) := by simp only [q11EdgeS005G025082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (234078282335639214225 : Int) * (39818502109616119486687025388687225748497210366872363884453143585791144940020929273862198472307492397 : Int) * (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 : Int) = (3106882192998989229546159978526543862838665579663621271164400848369144208446376977033626793224723507398034708236413915775 : Int) * 4768648929286901867649169 * 119451988087473890285393272923510127084814949688173095714914017101002230585879932224487440371065680551 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH1) = N3.frac (3106882192998989229546159978526543862838665579663621271164400848369144208446376977033626793224723507398034708236413915775) (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 + (3106882192998989229546159978526543862838665579663621271164400848369144208446376977033626793224723507398034708236413915775 : Int) * 1) * (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 : Int) = (189877971913701040223098439947275558929639762411652443271974291744075750255165068516506564800019131267150892563692178245453148 : Int) * 1 * 189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH1)) = N3.frac (189877971913701040223098439947275558929639762411652443271974291744075750255165068516506564800019131267150892563692178245453148) (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (189877971913701040223098439947275558929639762411652443271974291744075750255165068516506564800019131267150892563692178245453148 : Int) * 189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 = (189877971913701040223098439947275558929639762411652443271974291744075750255165068516506564800019131267150892563692178245453148 : Int) * 189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082E2LogY ^ 2) * q11EdgeS005G025082E2LogH1)) = q11EdgeS005G025082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 0 5 q11EdgeS005G025082E2LogH1 q11EdgeS005G025082E2LogH0 q11EdgeS005G025082E2LogH1_exact hBridge32
theorem q11EdgeS005G025082E2LogP0_exact : (q11EdgeS005G025082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082E2LogP0 := by
  have hBridge1 : q11EdgeS005G025082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082E2LogP1_exact : (q11EdgeS005G025082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082E2LogP1 := by
  have hBridge1 : q11EdgeS005G025082E2LogP1 = N3.frac (234078282335639214225) (4768648929286901867649169) := by simp only [q11EdgeS005G025082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge10 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (234078282335639214225 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 1 * 4768648929286901867649169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E2LogP0 * (q11EdgeS005G025082E2LogY ^ 2)) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (234078282335639214225 : Int) * 4768648929286901867649169 = (234078282335639214225 : Int) * 4768648929286901867649169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E2LogP0 * (q11EdgeS005G025082E2LogY ^ 2)) = q11EdgeS005G025082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 0 q11EdgeS005G025082E2LogP0 q11EdgeS005G025082E2LogP1 q11EdgeS005G025082E2LogP0_exact hBridge19
theorem q11EdgeS005G025082E2LogP2_exact : (q11EdgeS005G025082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082E2LogP2 := by
  have hBridge1 : q11EdgeS005G025082E2LogP2 = N3.frac (54792642261203225387889605025575442350625) (22740012610789115608868931680840583285618466390561) := by simp only [q11EdgeS005G025082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E2LogP1 = N3.frac (234078282335639214225) (4768648929286901867649169) := by simp only [q11EdgeS005G025082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge10 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge9.trans hBridge8
  have hInt11 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22740012610789115608868931680840583285618466390561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (234078282335639214225 : Int) * (234078282335639214225 : Int) * (22740012610789115608868931680840583285618466390561 : Int) = (54792642261203225387889605025575442350625 : Int) * 4768648929286901867649169 * 4768648929286901867649169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E2LogP1 * (q11EdgeS005G025082E2LogY ^ 2)) = N3.frac (54792642261203225387889605025575442350625) (22740012610789115608868931680840583285618466390561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22740012610789115608868931680840583285618466390561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22740012610789115608868931680840583285618466390561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (54792642261203225387889605025575442350625 : Int) * 22740012610789115608868931680840583285618466390561 = (54792642261203225387889605025575442350625 : Int) * 22740012610789115608868931680840583285618466390561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E2LogP1 * (q11EdgeS005G025082E2LogY ^ 2)) = q11EdgeS005G025082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 1 q11EdgeS005G025082E2LogP1 q11EdgeS005G025082E2LogP2 q11EdgeS005G025082E2LogP1_exact hBridge19
theorem q11EdgeS005G025082E2LogP3_exact : (q11EdgeS005G025082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082E2LogP3 := by
  have hBridge1 : q11EdgeS005G025082E2LogP3 = N3.frac (12825767585133605645517760122272103468654094125270561937640625) (108439136788410162081491066819211314952922247840303741227239356285681093809) := by simp only [q11EdgeS005G025082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E2LogP2 = N3.frac (54792642261203225387889605025575442350625) (22740012610789115608868931680840583285618466390561) := by simp only [q11EdgeS005G025082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge10 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge9.trans hBridge8
  have hInt11 : (22740012610789115608868931680840583285618466390561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (108439136788410162081491066819211314952922247840303741227239356285681093809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54792642261203225387889605025575442350625 : Int) * (234078282335639214225 : Int) * (108439136788410162081491066819211314952922247840303741227239356285681093809 : Int) = (12825767585133605645517760122272103468654094125270561937640625 : Int) * 22740012610789115608868931680840583285618466390561 * 4768648929286901867649169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E2LogP2 * (q11EdgeS005G025082E2LogY ^ 2)) = N3.frac (12825767585133605645517760122272103468654094125270561937640625) (108439136788410162081491066819211314952922247840303741227239356285681093809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108439136788410162081491066819211314952922247840303741227239356285681093809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (108439136788410162081491066819211314952922247840303741227239356285681093809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12825767585133605645517760122272103468654094125270561937640625 : Int) * 108439136788410162081491066819211314952922247840303741227239356285681093809 = (12825767585133605645517760122272103468654094125270561937640625 : Int) * 108439136788410162081491066819211314952922247840303741227239356285681093809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E2LogP2 * (q11EdgeS005G025082E2LogY ^ 2)) = q11EdgeS005G025082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 2 q11EdgeS005G025082E2LogP2 q11EdgeS005G025082E2LogP3 q11EdgeS005G025082E2LogP2_exact hBridge19
theorem q11EdgeS005G025082E2LogP4_exact : (q11EdgeS005G025082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082E2LogP4 := by
  have hBridge1 : q11EdgeS005G025082E2LogP4 = N3.frac (3002233645964193704075017480412168817190239934966582994072508757680142825437890625) (517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721) := by simp only [q11EdgeS005G025082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E2LogP3 = N3.frac (12825767585133605645517760122272103468654094125270561937640625) (108439136788410162081491066819211314952922247840303741227239356285681093809) := by simp only [q11EdgeS005G025082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge10 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge9.trans hBridge8
  have hInt11 : (108439136788410162081491066819211314952922247840303741227239356285681093809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12825767585133605645517760122272103468654094125270561937640625 : Int) * (234078282335639214225 : Int) * (517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721 : Int) = (3002233645964193704075017480412168817190239934966582994072508757680142825437890625 : Int) * 108439136788410162081491066819211314952922247840303741227239356285681093809 * 4768648929286901867649169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E2LogP3 * (q11EdgeS005G025082E2LogY ^ 2)) = N3.frac (3002233645964193704075017480412168817190239934966582994072508757680142825437890625) (517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3002233645964193704075017480412168817190239934966582994072508757680142825437890625 : Int) * 517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721 = (3002233645964193704075017480412168817190239934966582994072508757680142825437890625 : Int) * 517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E2LogP3 * (q11EdgeS005G025082E2LogY ^ 2)) = q11EdgeS005G025082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 3 q11EdgeS005G025082E2LogP3 q11EdgeS005G025082E2LogP4 q11EdgeS005G025082E2LogP3_exact hBridge19
theorem q11EdgeS005G025082E2LogP5_exact : (q11EdgeS005G025082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082E2LogP5 := by
  have hBridge1 : q11EdgeS005G025082E2LogP5 = N3.frac (702757695017562037616375308256280176200543102074549278774308051191466810195321407019651200916494140625) (2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849) := by simp only [q11EdgeS005G025082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E2LogP4 = N3.frac (3002233645964193704075017480412168817190239934966582994072508757680142825437890625) (517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721) := by simp only [q11EdgeS005G025082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge10 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge9.trans hBridge8
  have hInt11 : (517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3002233645964193704075017480412168817190239934966582994072508757680142825437890625 : Int) * (234078282335639214225 : Int) * (2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849 : Int) = (702757695017562037616375308256280176200543102074549278774308051191466810195321407019651200916494140625 : Int) * 517108173538848009893477371963247303397467314667415998765861545891784547990822217422023551389894721 * 4768648929286901867649169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E2LogP4 * (q11EdgeS005G025082E2LogY ^ 2)) = N3.frac (702757695017562037616375308256280176200543102074549278774308051191466810195321407019651200916494140625) (2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (702757695017562037616375308256280176200543102074549278774308051191466810195321407019651200916494140625 : Int) * 2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849 = (702757695017562037616375308256280176200543102074549278774308051191466810195321407019651200916494140625 : Int) * 2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E2LogP4 * (q11EdgeS005G025082E2LogY ^ 2)) = q11EdgeS005G025082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 4 q11EdgeS005G025082E2LogP4 q11EdgeS005G025082E2LogP5 q11EdgeS005G025082E2LogP4_exact hBridge19
theorem q11EdgeS005G025082E2LogP6_exact : (q11EdgeS005G025082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082E2LogP6 := by
  have hBridge1 : q11EdgeS005G025082E2LogP6 = N3.frac (164500314147863922139927227104600579811510450061955963898374781660515829410535914592107589173166902109756099451191650390625) (11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481) := by simp only [q11EdgeS005G025082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E2LogP5 = N3.frac (702757695017562037616375308256280176200543102074549278774308051191466810195321407019651200916494140625) (2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849) := by simp only [q11EdgeS005G025082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge10 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge9.trans hBridge8
  have hInt11 : (2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (702757695017562037616375308256280176200543102074549278774308051191466810195321407019651200916494140625 : Int) * (234078282335639214225 : Int) * (11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481 : Int) = (164500314147863922139927227104600579811510450061955963898374781660515829410535914592107589173166902109756099451191650390625 : Int) * 2465907338071533003037258360873987433581518490208737398061079575886069884557878209604279625626310474592772656220570673136849 * 4768648929286901867649169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E2LogP5 * (q11EdgeS005G025082E2LogY ^ 2)) = N3.frac (164500314147863922139927227104600579811510450061955963898374781660515829410535914592107589173166902109756099451191650390625) (11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (164500314147863922139927227104600579811510450061955963898374781660515829410535914592107589173166902109756099451191650390625 : Int) * 11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481 = (164500314147863922139927227104600579811510450061955963898374781660515829410535914592107589173166902109756099451191650390625 : Int) * 11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E2LogP5 * (q11EdgeS005G025082E2LogY ^ 2)) = q11EdgeS005G025082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2LogY ^ 2) 5 q11EdgeS005G025082E2LogP5 q11EdgeS005G025082E2LogP6 q11EdgeS005G025082E2LogP5_exact hBridge19
def q11EdgeS005G025082E2LogPositive : QI := ⟨((1508839708143 : Rat) / 1099511627776), ((1508839708145 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082E2LogPositive_exact : logPos q11EdgeS005G025082E2LogArgument q11EdgeS005G025082E2LogK = q11EdgeS005G025082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082E2LogArgument q11EdgeS005G025082E2LogK q11EdgeS005G025082E2LogDown q11EdgeS005G025082E2LogUp q11EdgeS005G025082E2LogY q11EdgeS005G025082E2LogH0 q11EdgeS005G025082E2LogP6 q11EdgeS005G025082E2LogPositive
    q11EdgeS005G025082E2LogDown_exact q11EdgeS005G025082E2LogUp_exact q11EdgeS005G025082E2LogY_exact q11EdgeS005G025082E2LogH0_exact q11EdgeS005G025082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E2LogDown = N3.frac (1084212010711) (1099511627776) := by simp only [q11EdgeS005G025082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082E2LogUp = N3.frac (135526501339) (137438953472) := by simp only [q11EdgeS005G025082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082E2LogY = N3.frac (-15299617065) (2183723638487) := by simp only [q11EdgeS005G025082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082E2LogH0 = N3.frac (189877971913701040223098439947275558929639762411652443271974291744075750255165068516506564800019131267150892563692178245453148) (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373) := by simp only [q11EdgeS005G025082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082E2LogP6 = N3.frac (164500314147863922139927227104600579811510450061955963898374781660515829410535914592107589173166902109756099451191650390625) (11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481) := by simp only [q11EdgeS005G025082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1084212010711 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2183723638487 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-15299617065 : Int) * 1 < (0 : Int) * 2183723638487 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G025082E2LogY) = N3.frac (15299617065) (2183723638487) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-15299617065) (2183723638487))
  have hInt18 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-15299617065 : Int) * (189877971913701040223098439947275558929639762411652443271974291744075750255165068516506564800019131267150892563692178245453148 : Int) * (414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651 : Int) = (-2905060259358451142305568298992214841657329643295863275932842310208949961256601586667038072998901013061376869797446449691156741798770620 : Int) * 2183723638487 * 189874865031508041233868893787297032385776923746072779650703127343227381110956622139529531173225906543643494528983941831537373 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogH0) = N3.frac (-2905060259358451142305568298992214841657329643295863275932842310208949961256601586667038072998901013061376869797446449691156741798770620) (414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2905060259358451142305568298992214841657329643295863275932842310208949961256601586667038072998901013061376869797446449691156741798770620 : Int) * (414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651 : Int) = (-5810120518716902284611136597984429683314659286591726551865684620417899922513203173334076145997802026122753739594892899382313483597541240 : Int) * 1 * 414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogH0)) = N3.frac (-5810120518716902284611136597984429683314659286591726551865684620417899922513203173334076145997802026122753739594892899382313483597541240) (414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25678507562264454619038344790716676095444579454825051321216013830813126570373231997320598139053534276389559876568473795998804731189335306429705258919343242448247 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15299617065 : Int) * (164500314147863922139927227104600579811510450061955963898374781660515829410535914592107589173166902109756099451191650390625 : Int) * (25678507562264454619038344790716676095444579454825051321216013830813126570373231997320598139053534276389559876568473795998804731189335306429705258919343242448247 : Int) = (2516791813534519796469861921667677570893079765193731772538098735258877020352064169688791785629793575611608922151288908901920166015625 : Int) * 2183723638487 * 11759046387415530201064289428550100781452767501826874279512802552119643139335274159112399379342064794121157157997238412479990576679181367906658128481 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) = N3.frac (2516791813534519796469861921667677570893079765193731772538098735258877020352064169688791785629793575611608922151288908901920166015625) (25678507562264454619038344790716676095444579454825051321216013830813126570373231997320598139053534276389559876568473795998804731189335306429705258919343242448247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2183723638487 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-15299617065 : Int) * (-15299617065 : Int) * (4768648929286901867649169 : Int) = (234078282335639214225 : Int) * 2183723638487 * 2183723638487 := by decide +kernel
  have hBridge37 : (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) = N3.frac (234078282335639214225) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G025082E2LogY ^ 2) = (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogY) := pow_two q11EdgeS005G025082E2LogY
  have hBridge39 : (q11EdgeS005G025082E2LogY ^ 2) = N3.frac (234078282335639214225) (4768648929286901867649169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4768648929286901867649169 - (234078282335639214225 : Int) * 1) * (4768648929286901867649169 : Int) = (4768414851004566228434944 : Int) * 1 * 4768648929286901867649169 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2)) = N3.frac (4768414851004566228434944) (4768648929286901867649169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25678507562264454619038344790716676095444579454825051321216013830813126570373231997320598139053534276389559876568473795998804731189335306429705258919343242448247 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4768648929286901867649169 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (25677247083451220525339787357555330578262986083017227139088150288284903328061246280645079474050089321093527302659404815987800675023281638810071299823757869187072 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4768414851004566228434944 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2516791813534519796469861921667677570893079765193731772538098735258877020352064169688791785629793575611608922151288908901920166015625 : Int) * 4768648929286901867649169 * (25677247083451220525339787357555330578262986083017227139088150288284903328061246280645079474050089321093527302659404815987800675023281638810071299823757869187072 : Int) = (2516791813534519796469861921667677570893079765193731772538098735258877020352064169688791785629793575611608922151288908901920166015625 : Int) * 25678507562264454619038344790716676095444579454825051321216013830813126570373231997320598139053534276389559876568473795998804731189335306429705258919343242448247 * (4768414851004566228434944 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) / ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2))) = N3.frac (2516791813534519796469861921667677570893079765193731772538098735258877020352064169688791785629793575611608922151288908901920166015625) (25677247083451220525339787357555330578262986083017227139088150288284903328061246280645079474050089321093527302659404815987800675023281638810071299823757869187072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (25677247083451220525339787357555330578262986083017227139088150288284903328061246280645079474050089321093527302659404815987800675023281638810071299823757869187072 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12838623541725610262669893678777665289131493041508613569544075144142451664030623140322539737025044660546763651329702407993900337511640819405035649911878934593536 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2516791813534519796469861921667677570893079765193731772538098735258877020352064169688791785629793575611608922151288908901920166015625 : Int) * (12838623541725610262669893678777665289131493041508613569544075144142451664030623140322539737025044660546763651329702407993900337511640819405035649911878934593536 : Int) = (2516791813534519796469861921667677570893079765193731772538098735258877020352064169688791785629793575611608922151288908901920166015625 : Int) * 1 * 25677247083451220525339787357555330578262986083017227139088150288284903328061246280645079474050089321093527302659404815987800675023281638810071299823757869187072 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) / ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2)))) = N3.frac (2516791813534519796469861921667677570893079765193731772538098735258877020352064169688791785629793575611608922151288908901920166015625) (12838623541725610262669893678777665289131493041508613569544075144142451664030623140322539737025044660546763651329702407993900337511640819405035649911878934593536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G025082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G025082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G025082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G025082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((135526501339 : Int) * 1099511627776 - (1084212010711 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G025082E2LogUp - q11EdgeS005G025082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1084212010711 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1084212010711 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1084212010711 : Int) = (1 : Int) * 1099511627776 * (1084212010711 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082E2LogUp - q11EdgeS005G025082E2LogDown) / q11EdgeS005G025082E2LogDown) = N3.frac (1) (1084212010711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12838623541725610262669893678777665289131493041508613569544075144142451664030623140322539737025044660546763651329702407993900337511640819405035649911878934593536 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-5810120518716902284611136597984429683314659286591726551865684620417899922513203173334076145997802026122753739594892899382313483597541240 : Int) * 12838623541725610262669893678777665289131493041508613569544075144142451664030623140322539737025044660546763651329702407993900337511640819405035649911878934593536 - (2516791813534519796469861921667677570893079765193731772538098735258877020352064169688791785629793575611608922151288908901920166015625 : Int) * 414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651) * (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 : Int) = (-13852532483788015328089294801791285070661172173702756157347102276957060055652995072022080895702587040907057339884507733085030448620178183480984400123398631748405 : Int) * 414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651 * 12838623541725610262669893678777665289131493041508613569544075144142451664030623140322539737025044660546763651329702407993900337511640819405035649911878934593536 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) / ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2))))) = N3.frac (-13852532483788015328089294801791285070661172173702756157347102276957060055652995072022080895702587040907057339884507733085030448620178183480984400123398631748405) (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G025082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-13852532483788015328089294801791285070661172173702756157347102276957060055652995072022080895702587040907057339884507733085030448620178183480984400123398631748405 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272) * (471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000 : Int) = (646878264851441138736647938222133479373812503792794159949591885299740899815687652394607316055212554807807985950698285249298510694676862000491794922549992486750145516523590268999 : Int) * 988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) / ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2))))) + ((q11EdgeS005G025082E2LogK : Rat) * L2.lo)) = N3.frac (646878264851441138736647938222133479373812503792794159949591885299740899815687652394607316055212554807807985950698285249298510694676862000491794922549992486750145516523590268999) (471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12838623541725610262669893678777665289131493041508613569544075144142451664030623140322539737025044660546763651329702407993900337511640819405035649911878934593536 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-5810120518716902284611136597984429683314659286591726551865684620417899922513203173334076145997802026122753739594892899382313483597541240 : Int) * 12838623541725610262669893678777665289131493041508613569544075144142451664030623140322539737025044660546763651329702407993900337511640819405035649911878934593536 + (2516791813534519796469861921667677570893079765193731772538098735258877020352064169688791785629793575611608922151288908901920166015625 : Int) * 414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651) * (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 : Int) = (-13852532483788015328089294414205345786345123517344020220524756359422776215818302101154875665835525906689175207810572746096819804432404172182492429227693065342155 : Int) * 414634231123832783699822605637126025022486258151096000455943246189822194356982411159760646403982166514694194134620291735560354972481674651 * 12838623541725610262669893678777665289131493041508613569544075144142451664030623140322539737025044660546763651329702407993900337511640819405035649911878934593536 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) / ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2))))) = N3.frac (-13852532483788015328089294414205345786345123517344020220524756359422776215818302101154875665835525906689175207810572746096819804432404172182492429227693065342155) (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1084212010711 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-13852532483788015328089294414205345786345123517344020220524756359422776215818302101154875665835525906689175207810572746096819804432404172182492429227693065342155 : Int) * 1084212010711 + (1 : Int) * 988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272) * (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 : Int) = (-13852532482876225011300063242537695240572087218642167475120150536183261422235012279551959720784186434052798422224479758065193987148712240103921025663990171929803 : Int) * 988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 * 1084212010711 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) / ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2))))) + ((q11EdgeS005G025082E2LogUp - q11EdgeS005G025082E2LogDown) / q11EdgeS005G025082E2LogDown)) = N3.frac (-13852532482876225011300063242537695240572087218642167475120150536183261422235012279551959720784186434052798422224479758065193987148712240103921025663990171929803) (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G025082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-13852532482876225011300063242537695240572087218642167475120150536183261422235012279551959720784186434052798422224479758065193987148712240103921025663990171929803 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272) * (471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000 : Int) = (646878264851875914241125620137740614102501816051320174819640981249469925238321667651807585149288290171989471144504878597202734167165379816180940977025872702398309068849043720121 : Int) * 988574012712871990225581813265880227263124964196163244854893786098968778130357981804835559750928438862100801152387085415530325988396343094187745043214677963702272 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) / ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2))))) + ((q11EdgeS005G025082E2LogUp - q11EdgeS005G025082E2LogDown) / q11EdgeS005G025082E2LogDown)) + ((q11EdgeS005G025082E2LogK : Rat) * L2.hi)) = N3.frac (646878264851875914241125620137740614102501816051320174819640981249469925238321667651807585149288290171989471144504878597202734167165379816180940977025872702398309068849043720121) (471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1508839708143 : Int) * 471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000 ≤ (646878264851441138736647938222133479373812503792794159949591885299740899815687652394607316055212554807807985950698285249298510694676862000491794922549992486750145516523590268999 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (646878264851441138736647938222133479373812503792794159949591885299740899815687652394607316055212554807807985950698285249298510694676862000491794922549992486750145516523590268999 : Int) * 1099511627776 < ((1508839708143 : Int)+1) * 471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) / ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2))))) + ((q11EdgeS005G025082E2LogK : Rat) * L2.lo))) = N3.frac (1508839708143) 1099511627776 := root129_rdn_cert (1508839708143 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1508839708145 : Int)-1) * 471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000 < (646878264851875914241125620137740614102501816051320174819640981249469925238321667651807585149288290171989471144504878597202734167165379816180940977025872702398309068849043720121 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (646878264851875914241125620137740614102501816051320174819640981249469925238321667651807585149288290171989471144504878597202734167165379816180940977025872702398309068849043720121 : Int) * 1099511627776 ≤ (1508839708145 : Int) * 471388822895465846169272333748760331756174547288972494533011334466442479195765486624162464023079127722788239074891607959523356432150050685018417855841959936000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) / ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2))))) + ((q11EdgeS005G025082E2LogUp - q11EdgeS005G025082E2LogDown) / q11EdgeS005G025082E2LogDown)) + ((q11EdgeS005G025082E2LogK : Rat) * L2.hi))) = N3.frac (1508839708145) 1099511627776 := root129_rup_cert (1508839708145 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G025082E2LogPositive.lo = N3.frac (1508839708143) (1099511627776) := by simp only [q11EdgeS005G025082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G025082E2LogPositive.hi = N3.frac (1508839708145) (1099511627776) := by simp only [q11EdgeS005G025082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1508839708143 : Int) * 1099511627776 = (1508839708143 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) / ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2))))) + ((q11EdgeS005G025082E2LogK : Rat) * L2.lo))) = q11EdgeS005G025082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1508839708145 : Int) * 1099511627776 = (1508839708145 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G025082E2LogY * q11EdgeS005G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082E2LogY) * q11EdgeS005G025082E2LogP6) / ((1 : Rat) - (q11EdgeS005G025082E2LogY ^ 2))))) + ((q11EdgeS005G025082E2LogUp - q11EdgeS005G025082E2LogDown) / q11EdgeS005G025082E2LogDown)) + ((q11EdgeS005G025082E2LogK : Rat) * L2.hi))) = q11EdgeS005G025082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G025082E2LogValue : QI := ⟨((1508839708143 : Rat) / 1099511627776), ((1508839708145 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082E2LogValue_exact : logI q11EdgeS005G025082E2LogArgument = q11EdgeS005G025082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082E2LogArgument q11EdgeS005G025082E2LogK q11EdgeS005G025082E2LogPositive q11EdgeS005G025082E2LogValue q11EdgeS005G025082E2LogK_exact q11EdgeS005G025082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E2LogArgument = N3.frac (6691271652562540006225124256222430148117972561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (6691271652562540006225124256222430148117972561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082E2LogPositive.lo = N3.frac (1508839708143) (1099511627776) := by simp only [q11EdgeS005G025082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082E2LogPositive.hi = N3.frac (1508839708145) (1099511627776) := by simp only [q11EdgeS005G025082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082E2LogValue.lo = N3.frac (1508839708143) (1099511627776) := by simp only [q11EdgeS005G025082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082E2LogValue.hi = N3.frac (1508839708145) (1099511627776) := by simp only [q11EdgeS005G025082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1508839708143 : Int) * 1099511627776 = (1508839708143 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082E2LogPositive.lo = q11EdgeS005G025082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1508839708145 : Int) * 1099511627776 = (1508839708145 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082E2LogPositive.hi = q11EdgeS005G025082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082E2AtanMagnitude : Rat := ((75778711111303948956919 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082E2AtanReduced : Rat := ((30803548413650000000000 : Rat) / 75778711111303948956919)
def q11EdgeS005G025082E2AtanRatio : Rat := ((-14171614284003948956919 : Rat) / 182360970636257897913838)
def q11EdgeS005G025082E2AtanDown : Rat := ((-5340319887 : Rat) / 68719476736)
def q11EdgeS005G025082E2AtanUp : Rat := ((-85445118191 : Rat) / 1099511627776)
def q11EdgeS005G025082E2AtanIndex : Nat := 2
theorem q11EdgeS005G025082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082E2AtanArgument = q11EdgeS005G025082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082E2AtanArgument = N3.frac (-75778711111303948956919) (30803548413650000000000) := by simp only [q11EdgeS005G025082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-75778711111303948956919 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G025082E2AtanArgument) = N3.frac (75778711111303948956919) (30803548413650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-75778711111303948956919) (30803548413650000000000))
  have hBridge8 : q11EdgeS005G025082E2AtanMagnitude = N3.frac (75778711111303948956919) (30803548413650000000000) := by simp only [q11EdgeS005G025082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (75778711111303948956919 : Int) * 30803548413650000000000 = (75778711111303948956919 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G025082E2AtanArgument) = q11EdgeS005G025082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G025082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082E2AtanMagnitude = q11EdgeS005G025082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G025082E2AtanMagnitude = N3.frac (75778711111303948956919) (30803548413650000000000) := by simp only [q11EdgeS005G025082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 30803548413650000000000 < (75778711111303948956919 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G025082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (75778711111303948956919 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (75778711111303948956919 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 30803548413650000000000 * (75778711111303948956919 : Int) = (30803548413650000000000 : Int) * 1 * (75778711111303948956919 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G025082E2AtanMagnitude) = N3.frac (30803548413650000000000) (75778711111303948956919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G025082E2AtanReduced = N3.frac (30803548413650000000000) (75778711111303948956919) := by simp only [q11EdgeS005G025082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (75778711111303948956919 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (75778711111303948956919 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (30803548413650000000000 : Int) * 75778711111303948956919 = (30803548413650000000000 : Int) * 75778711111303948956919 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G025082E2AtanMagnitude) = q11EdgeS005G025082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G025082E2AtanIndex_exact : atIdx q11EdgeS005G025082E2AtanReduced = q11EdgeS005G025082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G025082E2AtanReduced = N3.frac (30803548413650000000000) (75778711111303948956919) := by simp only [q11EdgeS005G025082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (75778711111303948956919 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 75778711111303948956919 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (75778711111303948956919 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 75778711111303948956919 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (75778711111303948956919 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (30803548413650000000000 : Int) * 8 < (5 : Int) * 75778711111303948956919 := by decide +kernel
  have hBridge37 : q11EdgeS005G025082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G025082E2AtanIndex]
theorem q11EdgeS005G025082E2AtanRatio_exact : (q11EdgeS005G025082E2AtanReduced - (q11EdgeS005G025082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082E2AtanReduced * ((q11EdgeS005G025082E2AtanIndex : Rat) / 4)) = q11EdgeS005G025082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G025082E2AtanReduced = N3.frac (30803548413650000000000) (75778711111303948956919) := by simp only [q11EdgeS005G025082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G025082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G025082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G025082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (75778711111303948956919 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (151557422222607897913838 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((30803548413650000000000 : Int) * 2 - (1 : Int) * 75778711111303948956919) * (151557422222607897913838 : Int) = (-14171614284003948956919 : Int) * 75778711111303948956919 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082E2AtanReduced - ((q11EdgeS005G025082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-14171614284003948956919) (151557422222607897913838) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (75778711111303948956919 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (75778711111303948956919 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30803548413650000000000 : Int) * (1 : Int) * (75778711111303948956919 : Int) = (15401774206825000000000 : Int) * 75778711111303948956919 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082E2AtanReduced * ((q11EdgeS005G025082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (15401774206825000000000) (75778711111303948956919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (75778711111303948956919 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (75778711111303948956919 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 75778711111303948956919 + (15401774206825000000000 : Int) * 1) * (75778711111303948956919 : Int) = (91180485318128948956919 : Int) * 1 * 75778711111303948956919 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082E2AtanReduced * ((q11EdgeS005G025082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (91180485318128948956919) (75778711111303948956919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (151557422222607897913838 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (75778711111303948956919 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (182360970636257897913838 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (91180485318128948956919 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-14171614284003948956919 : Int) * 75778711111303948956919 * (182360970636257897913838 : Int) = (-14171614284003948956919 : Int) * 151557422222607897913838 * (91180485318128948956919 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082E2AtanReduced - ((q11EdgeS005G025082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082E2AtanReduced * ((q11EdgeS005G025082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-14171614284003948956919) (182360970636257897913838) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082E2AtanRatio = N3.frac (-14171614284003948956919) (182360970636257897913838) := by simp only [q11EdgeS005G025082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (182360970636257897913838 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (182360970636257897913838 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-14171614284003948956919 : Int) * 182360970636257897913838 = (-14171614284003948956919 : Int) * 182360970636257897913838 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082E2AtanReduced - ((q11EdgeS005G025082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082E2AtanReduced * ((q11EdgeS005G025082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082E2AtanDown_exact : rdn q11EdgeS005G025082E2AtanRatio = q11EdgeS005G025082E2AtanDown := by
  have hBridge1 : q11EdgeS005G025082E2AtanRatio = N3.frac (-14171614284003948956919) (182360970636257897913838) := by simp only [q11EdgeS005G025082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (182360970636257897913838 : Nat) := by decide +kernel
  have hInt3 : (-85445118192 : Int) * 182360970636257897913838 ≤ (-14171614284003948956919 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-14171614284003948956919 : Int) * 1099511627776 < ((-85445118192 : Int)+1) * 182360970636257897913838 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082E2AtanRatio) = N3.frac (-85445118192) 1099511627776 := root129_rdn_cert (-85445118192 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-85445118192 : Int) * 68719476736 = (-5340319887 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082E2AtanRatio) = q11EdgeS005G025082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082E2AtanUp_exact : rup q11EdgeS005G025082E2AtanRatio = q11EdgeS005G025082E2AtanUp := by
  have hBridge1 : q11EdgeS005G025082E2AtanRatio = N3.frac (-14171614284003948956919) (182360970636257897913838) := by simp only [q11EdgeS005G025082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (182360970636257897913838 : Nat) := by decide +kernel
  have hInt3 : ((-85445118191 : Int)-1) * 182360970636257897913838 < (-14171614284003948956919 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-14171614284003948956919 : Int) * 1099511627776 ≤ (-85445118191 : Int) * 182360970636257897913838 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082E2AtanRatio) = N3.frac (-85445118191) 1099511627776 := root129_rup_cert (-85445118191 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082E2AtanUp = N3.frac (-85445118191) (1099511627776) := by simp only [q11EdgeS005G025082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-85445118191 : Int) * 1099511627776 = (-85445118191 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082E2AtanRatio) = q11EdgeS005G025082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082E2AtanH0 : Rat := ((128910755426646755289982890166046818392430221704372273369039789637181675453709552383102715341043584887538518811 : Rat) / (55 * 2 ^ 360))
def q11EdgeS005G025082E2AtanH1 : Rat := ((27254091243475929992463035763508712562820931303317419437018623600971017606377302792642703 : Rat) / (165 * 2 ^ 288))
def q11EdgeS005G025082E2AtanH2 : Rat := ((1153461458227935309046778610453012866318710265528533452431761602011 : Rat) / (55 * 2 ^ 216))
def q11EdgeS005G025082E2AtanH3 : Rat := ((244161651849844642069705671615442439007746631 : Rat) / (77 * 2 ^ 144))
def q11EdgeS005G025082E2AtanH4 : Rat := ((51689360163106708115735 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G025082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082E2AtanP1 : Rat := ((28519016495487692769 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G025082E2AtanP2 : Rat := ((813334301869899121272444293546934887361 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G025082E2AtanP3 : Rat := ((23195494371373619641356457176837683270257479526374789192609 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G025082E2AtanP4 : Rat := ((661512686598196189237999901297440938638660493927424246069342332558589757544321 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G025082E2AtanP5 : Rat := ((18865691221068337511980364155844818202209717134999706833248886111643491777518958786166723548714849 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G025082E2AtanP6 : Rat := ((538030959132425270217097074136089395437887475345678039865863951298032524096413113443720919666326242985564506100226881 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G025082E2AtanH6_exact : hsum (-q11EdgeS005G025082E2AtanDown ^ 2) 6 0 = q11EdgeS005G025082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge8 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (-28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082E2AtanH5_exact : hsum (-q11EdgeS005G025082E2AtanDown ^ 2) 5 1 = q11EdgeS005G025082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge8 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (-28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-28519016495487692769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH6)) = q11EdgeS005G025082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E2AtanDown ^ 2) 5 0 q11EdgeS005G025082E2AtanH6 q11EdgeS005G025082E2AtanH5 q11EdgeS005G025082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ed5394c03a4db7a5 : q11EdgeS005G025082E2AtanH4 = N3.frac (51689360163106708115735) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanH4_exact : hsum (-q11EdgeS005G025082E2AtanDown ^ 2) 4 2 = q11EdgeS005G025082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge8 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (-28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E2AtanH4 = N3.frac (51689360163106708115735) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ed5394c03a4db7a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-28519016495487692769 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-28519016495487692769 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH5) = N3.frac (-28519016495487692769) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-28519016495487692769 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51689360163106708115735 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH5)) = N3.frac (51689360163106708115735) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51689360163106708115735 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51689360163106708115735 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH5)) = q11EdgeS005G025082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E2AtanDown ^ 2) 4 1 q11EdgeS005G025082E2AtanH5 q11EdgeS005G025082E2AtanH4 q11EdgeS005G025082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9042beb95a77c95 : q11EdgeS005G025082E2AtanH3 = N3.frac (244161651849844642069705671615442439007746631) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanH3_exact : hsum (-q11EdgeS005G025082E2AtanDown ^ 2) 3 3 = q11EdgeS005G025082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge8 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (-28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E2AtanH3 = N3.frac (244161651849844642069705671615442439007746631) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b9042beb95a77c95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E2AtanH4 = N3.frac (51689360163106708115735) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ed5394c03a4db7a5
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-28519016495487692769 : Int) * (51689360163106708115735 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-163792190570316069598175626241362508291135 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH4) = N3.frac (-163792190570316069598175626241362508291135) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-163792190570316069598175626241362508291135 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (244161651849844642069705671615442439007746631 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH4)) = N3.frac (244161651849844642069705671615442439007746631) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (244161651849844642069705671615442439007746631 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (244161651849844642069705671615442439007746631 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH4)) = q11EdgeS005G025082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E2AtanDown ^ 2) 3 2 q11EdgeS005G025082E2AtanH4 q11EdgeS005G025082E2AtanH3 q11EdgeS005G025082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d116bfeba7431d56 : q11EdgeS005G025082E2AtanH2 = N3.frac (1153461458227935309046778610453012866318710265528533452431761602011) (((55 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanH2_exact : hsum (-q11EdgeS005G025082E2AtanDown ^ 2) 2 4 = q11EdgeS005G025082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge8 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (-28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E2AtanH2 = N3.frac (1153461458227935309046778610453012866318710265528533452431761602011) (((55 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d116bfeba7431d56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E2AtanH3 = N3.frac (244161651849844642069705671615442439007746631) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b9042beb95a77c95
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-28519016495487692769 : Int) * (244161651849844642069705671615442439007746631 : Int) * (((11 * 2 ^ 216 : Nat) : Int) : Int) = (-994750025238748926063938813472377837827156775501354273131830177 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH3) = N3.frac (-994750025238748926063938813472377837827156775501354273131830177) (((11 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 216 : Nat) : Int) + (-994750025238748926063938813472377837827156775501354273131830177 : Int) * 5) * (((55 * 2 ^ 216 : Nat) : Int) : Int) = (1153461458227935309046778610453012866318710265528533452431761602011 : Int) * 5 * ((11 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH3)) = N3.frac (1153461458227935309046778610453012866318710265528533452431761602011) (((55 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (1153461458227935309046778610453012866318710265528533452431761602011 : Int) * ((55 * 2 ^ 216 : Nat) : Int) = (1153461458227935309046778610453012866318710265528533452431761602011 : Int) * ((55 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH3)) = q11EdgeS005G025082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E2AtanDown ^ 2) 2 3 q11EdgeS005G025082E2AtanH3 q11EdgeS005G025082E2AtanH2 q11EdgeS005G025082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f27ce8172a508e68 : q11EdgeS005G025082E2AtanH1 = N3.frac (27254091243475929992463035763508712562820931303317419437018623600971017606377302792642703) (((165 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanH1_exact : hsum (-q11EdgeS005G025082E2AtanDown ^ 2) 1 5 = q11EdgeS005G025082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge8 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (-28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E2AtanH1 = N3.frac (27254091243475929992463035763508712562820931303317419437018623600971017606377302792642703) (((165 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f27ce8172a508e68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E2AtanH2 = N3.frac (1153461458227935309046778610453012866318710265528533452431761602011) (((55 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d116bfeba7431d56
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-28519016495487692769 : Int) * (1153461458227935309046778610453012866318710265528533452431761602011 : Int) * (((55 * 2 ^ 288 : Nat) : Int) : Int) = (-32895586354111775360995961522144547568052330178901674068965042717584909770677620558459 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((55 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH2) = N3.frac (-32895586354111775360995961522144547568052330178901674068965042717584909770677620558459) (((55 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 288 : Nat) : Int) + (-32895586354111775360995961522144547568052330178901674068965042717584909770677620558459 : Int) * 3) * (((165 * 2 ^ 288 : Nat) : Int) : Int) = (27254091243475929992463035763508712562820931303317419437018623600971017606377302792642703 : Int) * 3 * ((55 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH2)) = N3.frac (27254091243475929992463035763508712562820931303317419437018623600971017606377302792642703) (((165 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (27254091243475929992463035763508712562820931303317419437018623600971017606377302792642703 : Int) * ((165 * 2 ^ 288 : Nat) : Int) = (27254091243475929992463035763508712562820931303317419437018623600971017606377302792642703 : Int) * ((165 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH2)) = q11EdgeS005G025082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E2AtanDown ^ 2) 1 4 q11EdgeS005G025082E2AtanH2 q11EdgeS005G025082E2AtanH1 q11EdgeS005G025082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b5f4b2f363053c46 : q11EdgeS005G025082E2AtanH0 = N3.frac (128910755426646755289982890166046818392430221704372273369039789637181675453709552383102715341043584887538518811) (((55 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanH0_exact : hsum (-q11EdgeS005G025082E2AtanDown ^ 2) 0 6 = q11EdgeS005G025082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge8 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (-28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E2AtanH0 = N3.frac (128910755426646755289982890166046818392430221704372273369039789637181675453709552383102715341043584887538518811) (((55 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b5f4b2f363053c46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E2AtanH1 = N3.frac (27254091243475929992463035763508712562820931303317419437018623600971017606377302792642703) (((165 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f27ce8172a508e68
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-28519016495487692769 : Int) * (27254091243475929992463035763508712562820931303317419437018623600971017606377302792642703 : Int) * (((55 * 2 ^ 360 : Nat) : Int) : Int) = (-259086625914072243938542657366718113232318485585319519861213797089820927593912007400729570118693779217904869 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((165 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH1) = N3.frac (-259086625914072243938542657366718113232318485585319519861213797089820927593912007400729570118693779217904869) (((55 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 360 : Nat) : Int) + (-259086625914072243938542657366718113232318485585319519861213797089820927593912007400729570118693779217904869 : Int) * 1) * (((55 * 2 ^ 360 : Nat) : Int) : Int) = (128910755426646755289982890166046818392430221704372273369039789637181675453709552383102715341043584887538518811 : Int) * 1 * ((55 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH1)) = N3.frac (128910755426646755289982890166046818392430221704372273369039789637181675453709552383102715341043584887538518811) (((55 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (128910755426646755289982890166046818392430221704372273369039789637181675453709552383102715341043584887538518811 : Int) * ((55 * 2 ^ 360 : Nat) : Int) = (128910755426646755289982890166046818392430221704372273369039789637181675453709552383102715341043584887538518811 : Int) * ((55 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082E2AtanDown ^ 2)) * q11EdgeS005G025082E2AtanH1)) = q11EdgeS005G025082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E2AtanDown ^ 2) 0 5 q11EdgeS005G025082E2AtanH1 q11EdgeS005G025082E2AtanH0 q11EdgeS005G025082E2AtanH1_exact hBridge33
theorem q11EdgeS005G025082E2AtanP0_exact : (q11EdgeS005G025082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G025082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_337dc972d11ba0f1 : q11EdgeS005G025082E2AtanP1 = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanP1_exact : (q11EdgeS005G025082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G025082E2AtanP1 = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_337dc972d11ba0f1
  have hBridge2 : q11EdgeS005G025082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge10 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (28519016495487692769 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E2AtanP0 * (q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28519016495487692769 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (28519016495487692769 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E2AtanP0 * (q11EdgeS005G025082E2AtanDown ^ 2)) = q11EdgeS005G025082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2AtanDown ^ 2) 0 q11EdgeS005G025082E2AtanP0 q11EdgeS005G025082E2AtanP1 q11EdgeS005G025082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5f443ac3ec673899 : q11EdgeS005G025082E2AtanP2 = N3.frac (813334301869899121272444293546934887361) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanP2_exact : (q11EdgeS005G025082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G025082E2AtanP2 = N3.frac (813334301869899121272444293546934887361) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_5f443ac3ec673899
  have hBridge2 : q11EdgeS005G025082E2AtanP1 = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_337dc972d11ba0f1
  have hBridge3 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge10 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28519016495487692769 : Int) * (28519016495487692769 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (813334301869899121272444293546934887361 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E2AtanP1 * (q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (813334301869899121272444293546934887361) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (813334301869899121272444293546934887361 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (813334301869899121272444293546934887361 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E2AtanP1 * (q11EdgeS005G025082E2AtanDown ^ 2)) = q11EdgeS005G025082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2AtanDown ^ 2) 1 q11EdgeS005G025082E2AtanP1 q11EdgeS005G025082E2AtanP2 q11EdgeS005G025082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fbb0bce37b676302 : q11EdgeS005G025082E2AtanP3 = N3.frac (23195494371373619641356457176837683270257479526374789192609) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanP3_exact : (q11EdgeS005G025082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G025082E2AtanP3 = N3.frac (23195494371373619641356457176837683270257479526374789192609) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fbb0bce37b676302
  have hBridge2 : q11EdgeS005G025082E2AtanP2 = N3.frac (813334301869899121272444293546934887361) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_5f443ac3ec673899
  have hBridge3 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge10 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (813334301869899121272444293546934887361 : Int) * (28519016495487692769 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (23195494371373619641356457176837683270257479526374789192609 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E2AtanP2 * (q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (23195494371373619641356457176837683270257479526374789192609) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23195494371373619641356457176837683270257479526374789192609 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (23195494371373619641356457176837683270257479526374789192609 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E2AtanP2 * (q11EdgeS005G025082E2AtanDown ^ 2)) = q11EdgeS005G025082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2AtanDown ^ 2) 2 q11EdgeS005G025082E2AtanP2 q11EdgeS005G025082E2AtanP3 q11EdgeS005G025082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_481f4f8a7adb2626 : q11EdgeS005G025082E2AtanP4 = N3.frac (661512686598196189237999901297440938638660493927424246069342332558589757544321) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanP4_exact : (q11EdgeS005G025082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G025082E2AtanP4 = N3.frac (661512686598196189237999901297440938638660493927424246069342332558589757544321) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_481f4f8a7adb2626
  have hBridge2 : q11EdgeS005G025082E2AtanP3 = N3.frac (23195494371373619641356457176837683270257479526374789192609) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fbb0bce37b676302
  have hBridge3 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge10 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23195494371373619641356457176837683270257479526374789192609 : Int) * (28519016495487692769 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (661512686598196189237999901297440938638660493927424246069342332558589757544321 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E2AtanP3 * (q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (661512686598196189237999901297440938638660493927424246069342332558589757544321) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (661512686598196189237999901297440938638660493927424246069342332558589757544321 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (661512686598196189237999901297440938638660493927424246069342332558589757544321 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E2AtanP3 * (q11EdgeS005G025082E2AtanDown ^ 2)) = q11EdgeS005G025082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2AtanDown ^ 2) 3 q11EdgeS005G025082E2AtanP3 q11EdgeS005G025082E2AtanP4 q11EdgeS005G025082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7fe055e7d0dee8c2 : q11EdgeS005G025082E2AtanP5 = N3.frac (18865691221068337511980364155844818202209717134999706833248886111643491777518958786166723548714849) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanP5_exact : (q11EdgeS005G025082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G025082E2AtanP5 = N3.frac (18865691221068337511980364155844818202209717134999706833248886111643491777518958786166723548714849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7fe055e7d0dee8c2
  have hBridge2 : q11EdgeS005G025082E2AtanP4 = N3.frac (661512686598196189237999901297440938638660493927424246069342332558589757544321) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_481f4f8a7adb2626
  have hBridge3 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge10 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (661512686598196189237999901297440938638660493927424246069342332558589757544321 : Int) * (28519016495487692769 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (18865691221068337511980364155844818202209717134999706833248886111643491777518958786166723548714849 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E2AtanP4 * (q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (18865691221068337511980364155844818202209717134999706833248886111643491777518958786166723548714849) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18865691221068337511980364155844818202209717134999706833248886111643491777518958786166723548714849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (18865691221068337511980364155844818202209717134999706833248886111643491777518958786166723548714849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E2AtanP4 * (q11EdgeS005G025082E2AtanDown ^ 2)) = q11EdgeS005G025082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2AtanDown ^ 2) 4 q11EdgeS005G025082E2AtanP4 q11EdgeS005G025082E2AtanP5 q11EdgeS005G025082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dd99061d1930b39c : q11EdgeS005G025082E2AtanP6 = N3.frac (538030959132425270217097074136089395437887475345678039865863951298032524096413113443720919666326242985564506100226881) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanP6_exact : (q11EdgeS005G025082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G025082E2AtanP6 = N3.frac (538030959132425270217097074136089395437887475345678039865863951298032524096413113443720919666326242985564506100226881) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_dd99061d1930b39c
  have hBridge2 : q11EdgeS005G025082E2AtanP5 = N3.frac (18865691221068337511980364155844818202209717134999706833248886111643491777518958786166723548714849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7fe055e7d0dee8c2
  have hBridge3 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5340319887 : Int) * (-5340319887 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (28519016495487692769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E2AtanDown ^ 2) = (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanDown) := pow_two q11EdgeS005G025082E2AtanDown
  have hBridge10 : (q11EdgeS005G025082E2AtanDown ^ 2) = N3.frac (28519016495487692769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18865691221068337511980364155844818202209717134999706833248886111643491777518958786166723548714849 : Int) * (28519016495487692769 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (538030959132425270217097074136089395437887475345678039865863951298032524096413113443720919666326242985564506100226881 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E2AtanP5 * (q11EdgeS005G025082E2AtanDown ^ 2)) = N3.frac (538030959132425270217097074136089395437887475345678039865863951298032524096413113443720919666326242985564506100226881) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (538030959132425270217097074136089395437887475345678039865863951298032524096413113443720919666326242985564506100226881 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (538030959132425270217097074136089395437887475345678039865863951298032524096413113443720919666326242985564506100226881 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E2AtanP5 * (q11EdgeS005G025082E2AtanDown ^ 2)) = q11EdgeS005G025082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E2AtanDown ^ 2) 5 q11EdgeS005G025082E2AtanP5 q11EdgeS005G025082E2AtanP6 q11EdgeS005G025082E2AtanP5_exact hBridge19
def q11EdgeS005G025082E2AtanSeries : QI := ⟨((-42262916691025279959168092821388521907864292273741201882009299286929522518751993702600451954279536682195511196381058265478528705790370395209721 : Rat) / (715 * 2 ^ 468)), ((-42262916690529349193026600741995801384094350029882223411454507831987861859989259282749431837179081237217313325537788548036734496138881473429511 : Rat) / (715 * 2 ^ 468))⟩
def q11EdgeS005G025082E2AtanShifted : QI := ⟨((20064782301928296913923439901043151491766414601730807378966714049424957116680715637425622534277206124137333384092177803321919685301165757005853984832035199831 : Rat) / (68187713623046875 * 2 ^ 468)), ((4012956460395118511482778079801642508850913333270025051233255419042360413142562633268676434478312688578033579121872469172200734827460221616245074740887635797 : Rat) / (13637542724609375 * 2 ^ 468))⟩
def q11EdgeS005G025082E2AtanPositive : QI := ⟨((12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987 : Rat) / (13637542724609375 * 2 ^ 468)), ((61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609 : Rat) / (68187713623046875 * 2 ^ 468))⟩
def q11EdgeS005G025082E2AtanValue : QI := ⟨((-651298311375 : Rat) / 549755813888), ((-325649155687 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_219c2b91b3e45823 : q11EdgeS005G025082E2AtanSeries.lo = N3.frac (-42262916691025279959168092821388521907864292273741201882009299286929522518751993702600451954279536682195511196381058265478528705790370395209721) (((715 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ece3b4d446aa7ab : q11EdgeS005G025082E2AtanSeries.hi = N3.frac (-42262916690529349193026600741995801384094350029882223411454507831987861859989259282749431837179081237217313325537788548036734496138881473429511) (((715 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanSeries_exact : atser q11EdgeS005G025082E2AtanRatio = q11EdgeS005G025082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082E2AtanRatio q11EdgeS005G025082E2AtanDown q11EdgeS005G025082E2AtanUp q11EdgeS005G025082E2AtanH0 q11EdgeS005G025082E2AtanP6 q11EdgeS005G025082E2AtanSeries
    q11EdgeS005G025082E2AtanDown_exact q11EdgeS005G025082E2AtanUp_exact q11EdgeS005G025082E2AtanH0_exact q11EdgeS005G025082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E2AtanDown = N3.frac (-5340319887) (68719476736) := by simp only [q11EdgeS005G025082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082E2AtanUp = N3.frac (-85445118191) (1099511627776) := by simp only [q11EdgeS005G025082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082E2AtanH0 = N3.frac (128910755426646755289982890166046818392430221704372273369039789637181675453709552383102715341043584887538518811) (((55 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b5f4b2f363053c46
  have hBridge7 : q11EdgeS005G025082E2AtanP6 = N3.frac (538030959132425270217097074136089395437887475345678039865863951298032524096413113443720919666326242985564506100226881) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_dd99061d1930b39c
  have hInt8 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-5340319887 : Int) * 1 < (0 : Int) * 68719476736 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-5340319887 : Int) * (128910755426646755289982890166046818392430221704372273369039789637181675453709552383102715341043584887538518811 : Int) * (((55 * 2 ^ 396 : Nat) : Int) : Int) = (-688424670853114836999118080243476556434172483227678286324083678693737816057424870513351673499475043708694610484906894357 : Int) * 68719476736 * ((55 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanH0) = N3.frac (-688424670853114836999118080243476556434172483227678286324083678693737816057424870513351673499475043708694610484906894357) (((55 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G025082E2AtanDown) = N3.frac (5340319887) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5340319887) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5340319887 : Int) * (538030959132425270217097074136089395437887475345678039865863951298032524096413113443720919666326242985564506100226881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2873257430876574937081712312418471542866757557856746635794852071553282552404881655091089882572011439645804385848374427816282447 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G025082E2AtanDown) * q11EdgeS005G025082E2AtanP6) = N3.frac (2873257430876574937081712312418471542866757557856746635794852071553282552404881655091089882572011439645804385848374427816282447) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2873257430876574937081712312418471542866757557856746635794852071553282552404881655091089882572011439645804385848374427816282447 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (2873257430876574937081712312418471542866757557856746635794852071553282552404881655091089882572011439645804385848374427816282447 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G025082E2AtanDown) * q11EdgeS005G025082E2AtanP6) / (13 : Rat)) = N3.frac (2873257430876574937081712312418471542866757557856746635794852071553282552404881655091089882572011439645804385848374427816282447) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-688424670853114836999118080243476556434172483227678286324083678693737816057424870513351673499475043708694610484906894357 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (2873257430876574937081712312418471542866757557856746635794852071553282552404881655091089882572011439645804385848374427816282447 : Int) * ((55 * 2 ^ 396 : Nat) : Int)) * (((715 * 2 ^ 468 : Nat) : Int) : Int) = (-42262916691025279959168092821388521907864292273741201882009299286929522518751993702600451954279536682195511196381058265478528705790370395209721 : Int) * ((55 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanH0) - (((-q11EdgeS005G025082E2AtanDown) * q11EdgeS005G025082E2AtanP6) / (13 : Rat))) = N3.frac (-42262916691025279959168092821388521907864292273741201882009299286929522518751993702600451954279536682195511196381058265478528705790370395209721) (((715 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-688424670853114836999118080243476556434172483227678286324083678693737816057424870513351673499475043708694610484906894357 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (2873257430876574937081712312418471542866757557856746635794852071553282552404881655091089882572011439645804385848374427816282447 : Int) * ((55 * 2 ^ 396 : Nat) : Int)) * (((715 * 2 ^ 468 : Nat) : Int) : Int) = (-42262916691024963900850696398145442919509926241871486538677935044799585085024122841519687417297476662308428275122697226996085384603310604140551 : Int) * ((55 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanH0) + (((-q11EdgeS005G025082E2AtanDown) * q11EdgeS005G025082E2AtanP6) / (13 : Rat))) = N3.frac (-42262916691024963900850696398145442919509926241871486538677935044799585085024122841519687417297476662308428275122697226996085384603310604140551) (((715 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-85445118191 : Int) * 68719476736 - (-5340319887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge44 : (q11EdgeS005G025082E2AtanUp - q11EdgeS005G025082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-42262916691024963900850696398145442919509926241871486538677935044799585085024122841519687417297476662308428275122697226996085384603310604140551 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 468 : Nat) : Int)) * (((715 * 2 ^ 468 : Nat) : Int) : Int) = (-42262916690529349193026600741995801384094350029882223411454507831987861859989259282749431837179081237217313325537788548036734496138881473429511 : Int) * ((715 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanH0) + (((-q11EdgeS005G025082E2AtanDown) * q11EdgeS005G025082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G025082E2AtanUp - q11EdgeS005G025082E2AtanDown)) = N3.frac (-42262916690529349193026600741995801384094350029882223411454507831987861859989259282749431837179081237217313325537788548036734496138881473429511) (((715 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G025082E2AtanSeries.lo = N3.frac (-42262916691025279959168092821388521907864292273741201882009299286929522518751993702600451954279536682195511196381058265478528705790370395209721) (((715 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_219c2b91b3e45823
  have hBridge53 : q11EdgeS005G025082E2AtanSeries.hi = N3.frac (-42262916690529349193026600741995801384094350029882223411454507831987861859989259282749431837179081237217313325537788548036734496138881473429511) (((715 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9ece3b4d446aa7ab
  have hInt54 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-42262916691025279959168092821388521907864292273741201882009299286929522518751993702600451954279536682195511196381058265478528705790370395209721 : Int) * ((715 * 2 ^ 468 : Nat) : Int) = (-42262916691025279959168092821388521907864292273741201882009299286929522518751993702600451954279536682195511196381058265478528705790370395209721 : Int) * ((715 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanH0) - (((-q11EdgeS005G025082E2AtanDown) * q11EdgeS005G025082E2AtanP6) / (13 : Rat))) = q11EdgeS005G025082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-42262916690529349193026600741995801384094350029882223411454507831987861859989259282749431837179081237217313325537788548036734496138881473429511 : Int) * ((715 * 2 ^ 468 : Nat) : Int) = (-42262916690529349193026600741995801384094350029882223411454507831987861859989259282749431837179081237217313325537788548036734496138881473429511 : Int) * ((715 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G025082E2AtanDown * q11EdgeS005G025082E2AtanH0) + (((-q11EdgeS005G025082E2AtanDown) * q11EdgeS005G025082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G025082E2AtanUp - q11EdgeS005G025082E2AtanDown)) = q11EdgeS005G025082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b220d72aedf8b877 : q11EdgeS005G025082E2AtanShifted.lo = N3.frac (20064782301928296913923439901043151491766414601730807378966714049424957116680715637425622534277206124137333384092177803321919685301165757005853984832035199831) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4adba87ba3e2216 : q11EdgeS005G025082E2AtanShifted.hi = N3.frac (4012956460395118511482778079801642508850913333270025051233255419042360413142562633268676434478312688578033579121872469172200734827460221616245074740887635797) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanShifted_exact : atanS q11EdgeS005G025082E2AtanReduced = q11EdgeS005G025082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082E2AtanReduced q11EdgeS005G025082E2AtanRatio q11EdgeS005G025082E2AtanIndex q11EdgeS005G025082E2AtanSeries q11EdgeS005G025082E2AtanShifted
    q11EdgeS005G025082E2AtanIndex_exact q11EdgeS005G025082E2AtanRatio_exact q11EdgeS005G025082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082E2AtanSeries.lo = N3.frac (-42262916691025279959168092821388521907864292273741201882009299286929522518751993702600451954279536682195511196381058265478528705790370395209721) (((715 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_219c2b91b3e45823
  have hBridge9 : q11EdgeS005G025082E2AtanSeries.hi = N3.frac (-42262916690529349193026600741995801384094350029882223411454507831987861859989259282749431837179081237217313325537788548036734496138881473429511) (((715 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9ece3b4d446aa7ab
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 468 : Nat) : Int) + (-42262916691025279959168092821388521907864292273741201882009299286929522518751993702600451954279536682195511196381058265478528705790370395209721 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) = (20064782301928296913923439901043151491766414601730807378966714049424957116680715637425622534277206124137333384092177803321919685301165757005853984832035199831 : Int) * 1000000000000000000000 * ((715 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G025082E2AtanSeries.lo) = N3.frac (20064782301928296913923439901043151491766414601730807378966714049424957116680715637425622534277206124137333384092177803321919685301165757005853984832035199831) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 468 : Nat) : Int) + (-42262916690529349193026600741995801384094350029882223411454507831987861859989259282749431837179081237217313325537788548036734496138881473429511 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) = (4012956460395118511482778079801642508850913333270025051233255419042360413142562633268676434478312688578033579121872469172200734827460221616245074740887635797 : Int) * 1000000000000000000000 * ((715 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G025082E2AtanSeries.hi) = N3.frac (4012956460395118511482778079801642508850913333270025051233255419042360413142562633268676434478312688578033579121872469172200734827460221616245074740887635797) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082E2AtanShifted.lo = N3.frac (20064782301928296913923439901043151491766414601730807378966714049424957116680715637425622534277206124137333384092177803321919685301165757005853984832035199831) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b220d72aedf8b877
  have hBridge21 : q11EdgeS005G025082E2AtanShifted.hi = N3.frac (4012956460395118511482778079801642508850913333270025051233255419042360413142562633268676434478312688578033579121872469172200734827460221616245074740887635797) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4adba87ba3e2216
  have hInt22 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (20064782301928296913923439901043151491766414601730807378966714049424957116680715637425622534277206124137333384092177803321919685301165757005853984832035199831 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) = (20064782301928296913923439901043151491766414601730807378966714049424957116680715637425622534277206124137333384092177803321919685301165757005853984832035199831 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G025082E2AtanSeries.lo) = q11EdgeS005G025082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (4012956460395118511482778079801642508850913333270025051233255419042360413142562633268676434478312688578033579121872469172200734827460221616245074740887635797 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) = (4012956460395118511482778079801642508850913333270025051233255419042360413142562633268676434478312688578033579121872469172200734827460221616245074740887635797 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G025082E2AtanSeries.hi) = q11EdgeS005G025082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e93b767fbe957d1f : q11EdgeS005G025082E2AtanPositive.lo = N3.frac (12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f39a3eaf48b58b33 : q11EdgeS005G025082E2AtanPositive.hi = N3.frac (61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E2AtanPositive_exact : atanP q11EdgeS005G025082E2AtanMagnitude = q11EdgeS005G025082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082E2AtanMagnitude q11EdgeS005G025082E2AtanReduced q11EdgeS005G025082E2AtanShifted q11EdgeS005G025082E2AtanPositive
    q11EdgeS005G025082E2AtanReduced_exact q11EdgeS005G025082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E2AtanMagnitude = N3.frac (75778711111303948956919) (30803548413650000000000) := by simp only [q11EdgeS005G025082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 30803548413650000000000 < (75778711111303948956919 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G025082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G025082E2AtanShifted.lo = N3.frac (20064782301928296913923439901043151491766414601730807378966714049424957116680715637425622534277206124137333384092177803321919685301165757005853984832035199831) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b220d72aedf8b877
  have hBridge24 : q11EdgeS005G025082E2AtanShifted.hi = N3.frac (4012956460395118511482778079801642508850913333270025051233255419042360413142562633268676434478312688578033579121872469172200734827460221616245074740887635797) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4adba87ba3e2216
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) - (4012956460395118511482778079801642508850913333270025051233255419042360413142562633268676434478312688578033579121872469172200734827460221616245074740887635797 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) = (12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082E2AtanShifted.hi) = N3.frac (12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) - (20064782301928296913923439901043151491766414601730807378966714049424957116680715637425622534277206124137333384092177803321919685301165757005853984832035199831 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) = (61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082E2AtanShifted.lo) = N3.frac (61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G025082E2AtanPositive.lo = N3.frac (12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e93b767fbe957d1f
  have hBridge46 : q11EdgeS005G025082E2AtanPositive.hi = N3.frac (61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f39a3eaf48b58b33
  have hInt47 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) = (12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082E2AtanShifted.hi) = q11EdgeS005G025082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) = (61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082E2AtanShifted.lo) = q11EdgeS005G025082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G025082E2AtanValue_exact : atanI q11EdgeS005G025082E2AtanArgument = q11EdgeS005G025082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082E2AtanArgument q11EdgeS005G025082E2AtanMagnitude q11EdgeS005G025082E2AtanPositive q11EdgeS005G025082E2AtanValue
    q11EdgeS005G025082E2AtanMagnitude_exact q11EdgeS005G025082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E2AtanArgument = N3.frac (-75778711111303948956919) (30803548413650000000000) := by simp only [q11EdgeS005G025082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-75778711111303948956919 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082E2AtanPositive.lo = N3.frac (12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e93b767fbe957d1f
  have hBridge10 : q11EdgeS005G025082E2AtanPositive.hi = N3.frac (61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f39a3eaf48b58b33
  have hBridge11 : (-q11EdgeS005G025082E2AtanPositive.hi) = N3.frac (-61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609) (((68187713623046875 * 2 ^ 468 : Nat) : Int)))
  have hInt12 : 0 < ((68187713623046875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : (-1302596622750 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) ≤ (-61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13710751168646932110112664972163016939328776982184757418825830286682492524806064338993563252339409177359567473704398213953944468173888554295412367618700476416 rfl
  have hInt14 : (-61567882976223396955584199628121887397408697971219001005535522981118311938471721819052370346302366537030279447024459639952553465702843144030946248172499133609 : Int) * 1099511627776 < ((-1302596622750 : Int)+1) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38258217618488960564163987291829307266956580306958483891300718954733216575301887178829096873694685760234952821143633508293779548272059349704587632381299523583 rfl
  have hBridge15 : (rdn (-q11EdgeS005G025082E2AtanPositive.hi)) = N3.frac (-1302596622750) 1099511627776 := root129_rdn_cert (-1302596622750 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G025082E2AtanPositive.lo) = N3.frac (-12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987) (((13637542724609375 * 2 ^ 468 : Nat) : Int)))
  have hInt17 : 0 < ((13637542724609375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((-1302596622748 : Int)-1) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) < (-12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2748778525622414417973935024136464545503067385924331798885549881900427612313053139237111891548738552869045628627575978627109233811633445459513802619342553087 rfl
  have hInt19 : (-12313576595235220262366780857244229376309832529055944301460906629777150156577798308785506432537493892137666326975420924545099375078493526868867247843573282987 : Int) * 1099511627776 ≤ (-1302596622748 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7645015231804764116881395428662000295754004071904316463139759966382714207708537164327420133658080434649858430342030365822435569477556135340486197380657446912 rfl
  have hBridge20 : (rup (-q11EdgeS005G025082E2AtanPositive.lo)) = N3.frac (-1302596622748) 1099511627776 := root129_rup_cert (-1302596622748 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082E2AtanValue.lo = N3.frac (-651298311375) (549755813888) := by simp only [q11EdgeS005G025082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G025082E2AtanValue.hi = N3.frac (-325649155687) (274877906944) := by simp only [q11EdgeS005G025082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1302596622750 : Int) * 549755813888 = (-651298311375 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G025082E2AtanPositive.hi)) = q11EdgeS005G025082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1302596622748 : Int) * 274877906944 = (-325649155687 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G025082E2AtanPositive.lo)) = q11EdgeS005G025082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G025082E2 : EV := ⟨⟨((-169638037017 : Rat) / 549755813888), ((-339276074029 : Rat) / 1099511627776)⟩, ⟨((1508839708143 : Rat) / 2199023255552), ((1508839708145 : Rat) / 2199023255552)⟩, ⟨((-651298311375 : Rat) / 549755813888), ((-325649155687 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G025082E2AtU_exact : edge q11EdgeS005G025082E2U q11EdgeS005G025082Y = q11EdgeS005G025082E2 := by
  refine q11Edge082_exact q11EdgeS005G025082E2U q11EdgeS005G025082Y q11EdgeS005G025082E2LogArgument q11EdgeS005G025082E2AtanArgument q11EdgeS005G025082E2LogValue q11EdgeS005G025082E2AtanValue q11EdgeS005G025082E2
    q11EdgeS005G025082E2LogArgument_exact q11EdgeS005G025082E2AtanArgument_exact q11EdgeS005G025082E2LogValue_exact q11EdgeS005G025082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E2U = N3.frac (-75778711111303948956919) (41187662129710700845000) := by simp only [q11EdgeS005G025082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (41187662129710700845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-75778711111303948956919 : Int) * 1 < (0 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G025082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082E2LogValue.lo = N3.frac (1508839708143) (1099511627776) := by simp only [q11EdgeS005G025082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082E2LogValue.hi = N3.frac (1508839708145) (1099511627776) := by simp only [q11EdgeS005G025082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1508839708143 : Int) * (2199023255552 : Int) = (1508839708143 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.lo) = N3.frac (1508839708143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1508839708145 : Int) * (2199023255552 : Int) = (1508839708145 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.hi) = N3.frac (1508839708145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082E2AtanValue.lo = N3.frac (-651298311375) (549755813888) := by simp only [q11EdgeS005G025082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082E2AtanValue.hi = N3.frac (-325649155687) (274877906944) := by simp only [q11EdgeS005G025082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1508839708145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-690183547407 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.hi) - (1 : Rat)) = N3.frac (-690183547407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-75778711111303948956919 : Int) * (-690183547407 : Int) * (90572626865052247076103457341440000 : Int) = (52301219652730006708494012837159033 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.hi) - (1 : Rat))) = N3.frac (52301219652730006708494012837159033) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (-651298311375 : Int) * (35379932369161034014102913024 : Int) = (-31347342290887976562919921875 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082E2AtanValue.lo) = N3.frac (-31347342290887976562919921875) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((52301219652730006708494012837159033 : Int) * 35379932369161034014102913024 + (-31347342290887976562919921875 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (-27947976611943213292580987162840967 : Int) * 90572626865052247076103457341440000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E2AtanValue.lo)) = N3.frac (-27947976611943213292580987162840967) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1508839708143 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-690183547409 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.lo) - (1 : Rat)) = N3.frac (-690183547409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-75778711111303948956919 : Int) * (-690183547409 : Int) * (90572626865052247076103457341440000 : Int) = (52301219652881564130716620735072871 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.lo) - (1 : Rat))) = N3.frac (52301219652881564130716620735072871) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (-325649155687 : Int) * (17689966184580517007051456512 : Int) = (-15673671145419923009261796875 : Int) * 8237532425942140169 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082E2AtanValue.hi) = N3.frac (-15673671145419923009261796875) (17689966184580517007051456512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((52301219652881564130716620735072871 : Int) * 17689966184580517007051456512 + (-15673671145419923009261796875 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (-27947976611668441676703779264927129 : Int) * 90572626865052247076103457341440000 * 17689966184580517007051456512 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E2AtanValue.hi)) = N3.frac (-27947976611668441676703779264927129) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt79 : (-339276074034 : Int) * 90572626865052247076103457341440000 ≤ (-27947976611943213292580987162840967 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-27947976611943213292580987162840967 : Int) * 1099511627776 < ((-339276074034 : Int)+1) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E2AtanValue.lo))) = N3.frac (-339276074034) 1099511627776 := root129_rdn_cert (-339276074034 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt83 : ((-339276074029 : Int)-1) * 90572626865052247076103457341440000 < (-27947976611668441676703779264927129 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-27947976611668441676703779264927129 : Int) * 1099511627776 ≤ (-339276074029 : Int) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E2AtanValue.hi))) = N3.frac (-339276074029) 1099511627776 := root129_rup_cert (-339276074029 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082E2.g.lo = N3.frac (-169638037017) (549755813888) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-339276074034 : Int) * 549755813888 = (-169638037017 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E2AtanValue.lo))) = q11EdgeS005G025082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082E2.g.hi = N3.frac (-339276074029) (1099511627776) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-339276074029 : Int) * 1099511627776 = (-339276074029 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E2AtanValue.hi))) = q11EdgeS005G025082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082E2.l.lo = N3.frac (1508839708143) (2199023255552) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1508839708143 : Int) * 2199023255552 = (1508839708143 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.lo) = q11EdgeS005G025082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082E2.l.hi = N3.frac (1508839708145) (2199023255552) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1508839708145 : Int) * 2199023255552 = (1508839708145 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E2LogValue.hi) = q11EdgeS005G025082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082E2.a.lo = N3.frac (-651298311375) (549755813888) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-651298311375 : Int) * 549755813888 = (-651298311375 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082E2AtanValue.lo = q11EdgeS005G025082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082E2.a.hi = N3.frac (-325649155687) (274877906944) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-325649155687 : Int) * 274877906944 = (-325649155687 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082E2AtanValue.hi = q11EdgeS005G025082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082E2_exact : edge (q11EdgeS005G025082X - 2) q11EdgeS005G025082Y = q11EdgeS005G025082E2 := by
  rw [q11EdgeS005G025082E2U_exact]
  exact q11EdgeS005G025082E2AtU_exact

end Li2Lean.P0.Q11Data
end
