/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G017.Coordinates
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

def q11EdgeS005G017082E2U : Rat := ((-6570984475290925854319 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082E2LogArgument : Rat := ((64758912273831372048002784247761240010953761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082E2AtanArgument : Rat := ((-6570984475290925854319 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082E2U_exact : q11EdgeS005G017082X - 2 = q11EdgeS005G017082E2U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 1 - (2 : Int) * 4542244663422437845000) * (4542244663422437845000 : Int) = (-6570984475290925854319 : Int) * 4542244663422437845000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X - (2 : Rat)) = N3.frac (-6570984475290925854319) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082E2U = N3.frac (-6570984475290925854319) (4542244663422437845000) := by simp only [q11EdgeS005G017082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-6570984475290925854319 : Int) * 4542244663422437845000 = (-6570984475290925854319 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X - (2 : Rat)) = q11EdgeS005G017082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082E2LogArgument_exact : q11EdgeS005G017082E2U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082E2LogArgument := by
  have hBridge1 : q11EdgeS005G017082E2U = N3.frac (-6570984475290925854319) (4542244663422437845000) := by simp only [q11EdgeS005G017082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6570984475290925854319 : Int) * (-6570984475290925854319 : Int) * (20631986582389615662979396202888244025000000 : Int) = (43177836974514364169297159247761240010953761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E2U * q11EdgeS005G017082E2U) = N3.frac (43177836974514364169297159247761240010953761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2U ^ 2) = (q11EdgeS005G017082E2U * q11EdgeS005G017082E2U) := pow_two q11EdgeS005G017082E2U
  have hBridge8 : (q11EdgeS005G017082E2U ^ 2) = N3.frac (43177836974514364169297159247761240010953761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (929108719135000000 : Int) * (929108719135000000 : Int) * (825279463295584626519175848115529761 : Int) = (863243011972680315148225000000000000 : Int) * 908448932684487569 * 908448932684487569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G017082Y * q11EdgeS005G017082Y) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G017082Y ^ 2) = (q11EdgeS005G017082Y * q11EdgeS005G017082Y) := pow_two q11EdgeS005G017082Y
  have hBridge16 : (q11EdgeS005G017082Y ^ 2) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := hBridge15.trans hBridge14
  have hInt17 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((43177836974514364169297159247761240010953761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (64758912273831372048002784247761240010953761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082E2U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (64758912273831372048002784247761240010953761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082E2LogArgument = N3.frac (64758912273831372048002784247761240010953761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64758912273831372048002784247761240010953761 : Int) * 20631986582389615662979396202888244025000000 = (64758912273831372048002784247761240010953761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082E2U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082E2AtanArgument_exact : q11EdgeS005G017082E2U / q11EdgeS005G017082Y = q11EdgeS005G017082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G017082E2U = N3.frac (-6570984475290925854319) (4542244663422437845000) := by simp only [q11EdgeS005G017082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6570984475290925854319 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (-6570984475290925854319 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E2U / q11EdgeS005G017082Y) = N3.frac (-6570984475290925854319) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082E2AtanArgument = N3.frac (-6570984475290925854319) (4645543595675000000000) := by simp only [q11EdgeS005G017082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-6570984475290925854319 : Int) * 4645543595675000000000 = (-6570984475290925854319 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082E2U / q11EdgeS005G017082Y) = q11EdgeS005G017082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082E2LogK : Int := 2
def q11EdgeS005G017082E2LogDown : Rat := ((107847069105 : Rat) / 137438953472)
def q11EdgeS005G017082E2LogUp : Rat := ((862776552841 : Rat) / 1099511627776)
def q11EdgeS005G017082E2LogY : Rat := ((-29591884367 : Rat) / 245286022577)
theorem q11EdgeS005G017082E2LogK_exact : logRed q11EdgeS005G017082E2LogArgument = q11EdgeS005G017082E2LogK := by
  have hBridge1 : q11EdgeS005G017082E2LogArgument = N3.frac (64758912273831372048002784247761240010953761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2801678223924382850569309656205831916967841 : Int) * 64758912273831372048002784247761240010953761 + (-8793803427416197231805138498833890155978623 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082E2LogArgument.num = (64758912273831372048002784247761240010953761 : Int) ∧ q11EdgeS005G017082E2LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (2801678223924382850569309656205831916967841) (-8793803427416197231805138498833890155978623) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 64758912273831372048002784247761240010953761 := by decide +kernel
  have hInt6 : (64758912273831372048002784247761240010953761 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 64758912273831372048002784247761240010953761 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 20631986582389615662979396202888244025000000 := by decide +kernel
  have hInt9 : (20631986582389615662979396202888244025000000 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 20631986582389615662979396202888244025000000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (82527946329558462651917584811552976100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64758912273831372048002784247761240010953761 : Int) * 1 * (82527946329558462651917584811552976100000000 : Int) = (64758912273831372048002784247761240010953761 : Int) * 20631986582389615662979396202888244025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082E2LogArgument / pow2z (2 : Int)) = N3.frac (64758912273831372048002784247761240010953761) (82527946329558462651917584811552976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (82527946329558462651917584811552976100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (64758912273831372048002784247761240010953761 : Int) * 3 ≤ (4 : Int) * 82527946329558462651917584811552976100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (82527946329558462651917584811552976100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 82527946329558462651917584811552976100000000 ≤ (64758912273831372048002784247761240010953761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G017082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 143 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 64758912273831372048002784247761240010953761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G017082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G017082E2LogDown_exact : rdn (q11EdgeS005G017082E2LogArgument / pow2z q11EdgeS005G017082E2LogK) = q11EdgeS005G017082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G017082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G017082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E2LogArgument = N3.frac (64758912273831372048002784247761240010953761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (82527946329558462651917584811552976100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (64758912273831372048002784247761240010953761 : Int) * 1 * (82527946329558462651917584811552976100000000 : Int) = (64758912273831372048002784247761240010953761 : Int) * 20631986582389615662979396202888244025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E2LogArgument / pow2z q11EdgeS005G017082E2LogK) = N3.frac (64758912273831372048002784247761240010953761) (82527946329558462651917584811552976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (82527946329558462651917584811552976100000000 : Nat) := by decide +kernel
  have hInt17 : (862776552840 : Int) * 82527946329558462651917584811552976100000000 ≤ (64758912273831372048002784247761240010953761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (64758912273831372048002784247761240010953761 : Int) * 1099511627776 < ((862776552840 : Int)+1) * 82527946329558462651917584811552976100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082E2LogArgument / pow2z q11EdgeS005G017082E2LogK)) = N3.frac (862776552840) 1099511627776 := root129_rdn_cert (862776552840 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082E2LogDown = N3.frac (107847069105) (137438953472) := by simp only [q11EdgeS005G017082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (862776552840 : Int) * 137438953472 = (107847069105 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082E2LogArgument / pow2z q11EdgeS005G017082E2LogK)) = q11EdgeS005G017082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082E2LogUp_exact : rup (q11EdgeS005G017082E2LogArgument / pow2z q11EdgeS005G017082E2LogK) = q11EdgeS005G017082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G017082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G017082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E2LogArgument = N3.frac (64758912273831372048002784247761240010953761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (82527946329558462651917584811552976100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (64758912273831372048002784247761240010953761 : Int) * 1 * (82527946329558462651917584811552976100000000 : Int) = (64758912273831372048002784247761240010953761 : Int) * 20631986582389615662979396202888244025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E2LogArgument / pow2z q11EdgeS005G017082E2LogK) = N3.frac (64758912273831372048002784247761240010953761) (82527946329558462651917584811552976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (82527946329558462651917584811552976100000000 : Nat) := by decide +kernel
  have hInt17 : ((862776552841 : Int)-1) * 82527946329558462651917584811552976100000000 < (64758912273831372048002784247761240010953761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (64758912273831372048002784247761240010953761 : Int) * 1099511627776 ≤ (862776552841 : Int) * 82527946329558462651917584811552976100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082E2LogArgument / pow2z q11EdgeS005G017082E2LogK)) = N3.frac (862776552841) 1099511627776 := root129_rup_cert (862776552841 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082E2LogUp = N3.frac (862776552841) (1099511627776) := by simp only [q11EdgeS005G017082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (862776552841 : Int) * 1099511627776 = (862776552841 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082E2LogArgument / pow2z q11EdgeS005G017082E2LogK)) = q11EdgeS005G017082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082E2LogY_exact : logCoordinate q11EdgeS005G017082E2LogDown = q11EdgeS005G017082E2LogY := by
  have hBridge1 : q11EdgeS005G017082E2LogDown = N3.frac (107847069105) (137438953472) := by simp only [q11EdgeS005G017082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((107847069105 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-29591884367 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082E2LogDown - (1 : Rat)) = N3.frac (-29591884367) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((107847069105 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (245286022577 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082E2LogDown + (1 : Rat)) = N3.frac (245286022577) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-29591884367 : Int) * 137438953472 * (245286022577 : Int) = (-29591884367 : Int) * 137438953472 * (245286022577 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082E2LogDown - (1 : Rat)) / (q11EdgeS005G017082E2LogDown + (1 : Rat))) = N3.frac (-29591884367) (245286022577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082E2LogDown = ((q11EdgeS005G017082E2LogDown - (1 : Rat)) / (q11EdgeS005G017082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082E2LogDown = N3.frac (-29591884367) (245286022577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-29591884367 : Int) * 245286022577 = (-29591884367 : Int) * 245286022577 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082E2LogDown = q11EdgeS005G017082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082E2LogH0 : Rat := ((2745058780587520978803702660888467397676587422593468082369960030308789029974541617896460322683057840680333099542991852 : Rat) / 2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785)
def q11EdgeS005G017082E2LogH1 : Rat := ((15267925947948875540603427787655074820774683595246756080802998388072084044219379620461248764003 : Rat) / 45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665)
def q11EdgeS005G017082E2LogH2 : Rat := ((152515118956709394648583140350433252608533031230505930368952396341793632 : Rat) / 754640388350089755962392777605985246330909973900376423284137865011433385)
def q11EdgeS005G017082E2LogH3 : Rat := ((362470759793361078590832705575286301807905564719 : Rat) / 2508559685823958317989042990902542623514347767413)
def q11EdgeS005G017082E2LogH4 : Rat := ((669698678171599181846420 : Rat) / 5956358054292810818371971)
def q11EdgeS005G017082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082E2LogP1 : Rat := ((875679620389898990689 : Rat) / 60165232871644553720929)
def q11EdgeS005G017082E2LogP2 : Rat := ((766814797566197600161875339300300908694721 : Rat) / 3619855246499218352076541112413481419212623041)
def q11EdgeS005G017082E2LogP3 : Rat := ((671484090842125154971113233572507743422074721060081262322452769 : Rat) / 217789433867269770840517396134483476574577193044841680601482789325089)
def q11EdgeS005G017082E2LogP4 : Rat := ((588004933766488604980610933318799583927551770208401869623312654533713158695973267841 : Rat) / 13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681)
def q11EdgeS005G017082E2LogP5 : Rat := ((514903937188026440539457691750011579825434880508846251702083116617103388623265667212163160959730962132449 : Rat) / 788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649)
def q11EdgeS005G017082E2LogP6 : Rat := ((450890884254075387412948668499907101909883679576731307049798969042203836338129697922366505076344621104964280697804744235767361 : Rat) / 47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921)
theorem q11EdgeS005G017082E2LogH6_exact : hsum (q11EdgeS005G017082E2LogY ^ 2) 6 0 = q11EdgeS005G017082E2LogH6 := by
  have hBridge1 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge8 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082E2LogH5_exact : hsum (q11EdgeS005G017082E2LogY ^ 2) 5 1 = q11EdgeS005G017082E2LogH5 := by
  have hBridge1 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge8 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (875679620389898990689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 60165232871644553720929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH6)) = q11EdgeS005G017082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 5 0 q11EdgeS005G017082E2LogH6 q11EdgeS005G017082E2LogH5 q11EdgeS005G017082E2LogH6_exact hBridge32
theorem q11EdgeS005G017082E2LogH4_exact : hsum (q11EdgeS005G017082E2LogY ^ 2) 4 2 = q11EdgeS005G017082E2LogH4 := by
  have hBridge1 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge8 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E2LogH4 = N3.frac (669698678171599181846420) (5956358054292810818371971) := by simp only [q11EdgeS005G017082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (661817561588090090930219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (875679620389898990689 : Int) * (1 : Int) * (661817561588090090930219 : Int) = (875679620389898990689 : Int) * 60165232871644553720929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH5) = N3.frac (875679620389898990689) (661817561588090090930219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (661817561588090090930219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5956358054292810818371971 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 661817561588090090930219 + (875679620389898990689 : Int) * 9) * (5956358054292810818371971 : Int) = (669698678171599181846420 : Int) * 9 * 661817561588090090930219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH5)) = N3.frac (669698678171599181846420) (5956358054292810818371971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5956358054292810818371971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5956358054292810818371971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (669698678171599181846420 : Int) * 5956358054292810818371971 = (669698678171599181846420 : Int) * 5956358054292810818371971 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH5)) = q11EdgeS005G017082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 4 1 q11EdgeS005G017082E2LogH5 q11EdgeS005G017082E2LogH4 q11EdgeS005G017082E2LogH5_exact hBridge32
theorem q11EdgeS005G017082E2LogH3_exact : hsum (q11EdgeS005G017082E2LogY ^ 2) 3 3 = q11EdgeS005G017082E2LogH3 := by
  have hBridge1 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge8 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E2LogH3 = N3.frac (362470759793361078590832705575286301807905564719) (2508559685823958317989042990902542623514347767413) := by simp only [q11EdgeS005G017082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E2LogH4 = N3.frac (669698678171599181846420) (5956358054292810818371971) := by simp only [q11EdgeS005G017082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5956358054292810818371971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (358365669403422616855577570128934660502049681059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (875679620389898990689 : Int) * (669698678171599181846420 : Int) * (358365669403422616855577570128934660502049681059 : Int) = (586441484276923105036447920907377329407983380 : Int) * 60165232871644553720929 * 5956358054292810818371971 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH4) = N3.frac (586441484276923105036447920907377329407983380) (358365669403422616855577570128934660502049681059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (358365669403422616855577570128934660502049681059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2508559685823958317989042990902542623514347767413 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 358365669403422616855577570128934660502049681059 + (586441484276923105036447920907377329407983380 : Int) * 7) * (2508559685823958317989042990902542623514347767413 : Int) = (362470759793361078590832705575286301807905564719 : Int) * 7 * 358365669403422616855577570128934660502049681059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH4)) = N3.frac (362470759793361078590832705575286301807905564719) (2508559685823958317989042990902542623514347767413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2508559685823958317989042990902542623514347767413 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2508559685823958317989042990902542623514347767413 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (362470759793361078590832705575286301807905564719 : Int) * 2508559685823958317989042990902542623514347767413 = (362470759793361078590832705575286301807905564719 : Int) * 2508559685823958317989042990902542623514347767413 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH4)) = q11EdgeS005G017082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 3 2 q11EdgeS005G017082E2LogH4 q11EdgeS005G017082E2LogH3 q11EdgeS005G017082E2LogH4_exact hBridge32
theorem q11EdgeS005G017082E2LogH2_exact : hsum (q11EdgeS005G017082E2LogY ^ 2) 2 4 = q11EdgeS005G017082E2LogH2 := by
  have hBridge1 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge8 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E2LogH2 = N3.frac (152515118956709394648583140350433252608533031230505930368952396341793632) (754640388350089755962392777605985246330909973900376423284137865011433385) := by simp only [q11EdgeS005G017082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E2LogH3 = N3.frac (362470759793361078590832705575286301807905564719) (2508559685823958317989042990902542623514347767413) := by simp only [q11EdgeS005G017082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2508559685823958317989042990902542623514347767413 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (150928077670017951192478555521197049266181994780075284656827573002286677 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (875679620389898990689 : Int) * (362470759793361078590832705575286301807905564719 : Int) * (150928077670017951192478555521197049266181994780075284656827573002286677 : Int) = (317408257338288691220916965847240668470207290086129142424964667901391 : Int) * 60165232871644553720929 * 2508559685823958317989042990902542623514347767413 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH3) = N3.frac (317408257338288691220916965847240668470207290086129142424964667901391) (150928077670017951192478555521197049266181994780075284656827573002286677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (150928077670017951192478555521197049266181994780075284656827573002286677 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (754640388350089755962392777605985246330909973900376423284137865011433385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 150928077670017951192478555521197049266181994780075284656827573002286677 + (317408257338288691220916965847240668470207290086129142424964667901391 : Int) * 5) * (754640388350089755962392777605985246330909973900376423284137865011433385 : Int) = (152515118956709394648583140350433252608533031230505930368952396341793632 : Int) * 5 * 150928077670017951192478555521197049266181994780075284656827573002286677 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH3)) = N3.frac (152515118956709394648583140350433252608533031230505930368952396341793632) (754640388350089755962392777605985246330909973900376423284137865011433385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (754640388350089755962392777605985246330909973900376423284137865011433385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (754640388350089755962392777605985246330909973900376423284137865011433385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (152515118956709394648583140350433252608533031230505930368952396341793632 : Int) * 754640388350089755962392777605985246330909973900376423284137865011433385 = (152515118956709394648583140350433252608533031230505930368952396341793632 : Int) * 754640388350089755962392777605985246330909973900376423284137865011433385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH3)) = q11EdgeS005G017082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 2 3 q11EdgeS005G017082E2LogH3 q11EdgeS005G017082E2LogH2 q11EdgeS005G017082E2LogH3_exact hBridge32
theorem q11EdgeS005G017082E2LogH1_exact : hsum (q11EdgeS005G017082E2LogY ^ 2) 1 5 = q11EdgeS005G017082E2LogH1 := by
  have hBridge1 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge8 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E2LogH1 = N3.frac (15267925947948875540603427787655074820774683595246756080802998388072084044219379620461248764003) (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665) := by simp only [q11EdgeS005G017082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E2LogH2 = N3.frac (152515118956709394648583140350433252608533031230505930368952396341793632) (754640388350089755962392777605985246330909973900376423284137865011433385) := by simp only [q11EdgeS005G017082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (754640388350089755962392777605985246330909973900376423284137865011433385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (875679620389898990689 : Int) * (152515118956709394648583140350433252608533031230505930368952396341793632 : Int) * (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 : Int) = (133554381471731570102335081538640801746140168501307970818922672184354690504133072984727492448 : Int) * 60165232871644553720929 * 754640388350089755962392777605985246330909973900376423284137865011433385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH2) = N3.frac (133554381471731570102335081538640801746140168501307970818922672184354690504133072984727492448) (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 + (133554381471731570102335081538640801746140168501307970818922672184354690504133072984727492448 : Int) * 3) * (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 : Int) = (15267925947948875540603427787655074820774683595246756080802998388072084044219379620461248764003 : Int) * 3 * 45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH2)) = N3.frac (15267925947948875540603427787655074820774683595246756080802998388072084044219379620461248764003) (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15267925947948875540603427787655074820774683595246756080802998388072084044219379620461248764003 : Int) * 45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 = (15267925947948875540603427787655074820774683595246756080802998388072084044219379620461248764003 : Int) * 45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH2)) = q11EdgeS005G017082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 1 4 q11EdgeS005G017082E2LogH2 q11EdgeS005G017082E2LogH1 q11EdgeS005G017082E2LogH2_exact hBridge32
theorem q11EdgeS005G017082E2LogH0_exact : hsum (q11EdgeS005G017082E2LogY ^ 2) 0 6 = q11EdgeS005G017082E2LogH0 := by
  have hBridge1 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge8 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E2LogH0 = N3.frac (2745058780587520978803702660888467397676587422593468082369960030308789029974541617896460322683057840680333099542991852) (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785) := by simp only [q11EdgeS005G017082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E2LogH1 = N3.frac (15267925947948875540603427787655074820774683595246756080802998388072084044219379620461248764003) (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665) := by simp only [q11EdgeS005G017082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (875679620389898990689 : Int) * (15267925947948875540603427787655074820774683595246756080802998388072084044219379620461248764003 : Int) * (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 : Int) = (13369811598240960029842564338844992342547952922994739873940294917134037488604289048099167901299193504581318455368067 : Int) * 60165232871644553720929 * 45403114699431431911503278118349302057085630280236344329952227147663188061145739642429563814665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH1) = N3.frac (13369811598240960029842564338844992342547952922994739873940294917134037488604289048099167901299193504581318455368067) (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 + (13369811598240960029842564338844992342547952922994739873940294917134037488604289048099167901299193504581318455368067 : Int) * 1) * (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 : Int) = (2745058780587520978803702660888467397676587422593468082369960030308789029974541617896460322683057840680333099542991852 : Int) * 1 * 2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH1)) = N3.frac (2745058780587520978803702660888467397676587422593468082369960030308789029974541617896460322683057840680333099542991852) (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2745058780587520978803702660888467397676587422593468082369960030308789029974541617896460322683057840680333099542991852 : Int) * 2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 = (2745058780587520978803702660888467397676587422593468082369960030308789029974541617896460322683057840680333099542991852 : Int) * 2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082E2LogY ^ 2) * q11EdgeS005G017082E2LogH1)) = q11EdgeS005G017082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 0 5 q11EdgeS005G017082E2LogH1 q11EdgeS005G017082E2LogH0 q11EdgeS005G017082E2LogH1_exact hBridge32
theorem q11EdgeS005G017082E2LogP0_exact : (q11EdgeS005G017082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082E2LogP0 := by
  have hBridge1 : q11EdgeS005G017082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082E2LogP1_exact : (q11EdgeS005G017082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082E2LogP1 := by
  have hBridge1 : q11EdgeS005G017082E2LogP1 = N3.frac (875679620389898990689) (60165232871644553720929) := by simp only [q11EdgeS005G017082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge10 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (875679620389898990689 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 1 * 60165232871644553720929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E2LogP0 * (q11EdgeS005G017082E2LogY ^ 2)) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (875679620389898990689 : Int) * 60165232871644553720929 = (875679620389898990689 : Int) * 60165232871644553720929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E2LogP0 * (q11EdgeS005G017082E2LogY ^ 2)) = q11EdgeS005G017082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 0 q11EdgeS005G017082E2LogP0 q11EdgeS005G017082E2LogP1 q11EdgeS005G017082E2LogP0_exact hBridge19
theorem q11EdgeS005G017082E2LogP2_exact : (q11EdgeS005G017082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082E2LogP2 := by
  have hBridge1 : q11EdgeS005G017082E2LogP2 = N3.frac (766814797566197600161875339300300908694721) (3619855246499218352076541112413481419212623041) := by simp only [q11EdgeS005G017082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E2LogP1 = N3.frac (875679620389898990689) (60165232871644553720929) := by simp only [q11EdgeS005G017082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge10 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge9.trans hBridge8
  have hInt11 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3619855246499218352076541112413481419212623041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (875679620389898990689 : Int) * (875679620389898990689 : Int) * (3619855246499218352076541112413481419212623041 : Int) = (766814797566197600161875339300300908694721 : Int) * 60165232871644553720929 * 60165232871644553720929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E2LogP1 * (q11EdgeS005G017082E2LogY ^ 2)) = N3.frac (766814797566197600161875339300300908694721) (3619855246499218352076541112413481419212623041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3619855246499218352076541112413481419212623041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3619855246499218352076541112413481419212623041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (766814797566197600161875339300300908694721 : Int) * 3619855246499218352076541112413481419212623041 = (766814797566197600161875339300300908694721 : Int) * 3619855246499218352076541112413481419212623041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E2LogP1 * (q11EdgeS005G017082E2LogY ^ 2)) = q11EdgeS005G017082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 1 q11EdgeS005G017082E2LogP1 q11EdgeS005G017082E2LogP2 q11EdgeS005G017082E2LogP1_exact hBridge19
theorem q11EdgeS005G017082E2LogP3_exact : (q11EdgeS005G017082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082E2LogP3 := by
  have hBridge1 : q11EdgeS005G017082E2LogP3 = N3.frac (671484090842125154971113233572507743422074721060081262322452769) (217789433867269770840517396134483476574577193044841680601482789325089) := by simp only [q11EdgeS005G017082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E2LogP2 = N3.frac (766814797566197600161875339300300908694721) (3619855246499218352076541112413481419212623041) := by simp only [q11EdgeS005G017082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge10 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge9.trans hBridge8
  have hInt11 : (3619855246499218352076541112413481419212623041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (217789433867269770840517396134483476574577193044841680601482789325089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (766814797566197600161875339300300908694721 : Int) * (875679620389898990689 : Int) * (217789433867269770840517396134483476574577193044841680601482789325089 : Int) = (671484090842125154971113233572507743422074721060081262322452769 : Int) * 3619855246499218352076541112413481419212623041 * 60165232871644553720929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E2LogP2 * (q11EdgeS005G017082E2LogY ^ 2)) = N3.frac (671484090842125154971113233572507743422074721060081262322452769) (217789433867269770840517396134483476574577193044841680601482789325089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (217789433867269770840517396134483476574577193044841680601482789325089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (217789433867269770840517396134483476574577193044841680601482789325089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (671484090842125154971113233572507743422074721060081262322452769 : Int) * 217789433867269770840517396134483476574577193044841680601482789325089 = (671484090842125154971113233572507743422074721060081262322452769 : Int) * 217789433867269770840517396134483476574577193044841680601482789325089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E2LogP2 * (q11EdgeS005G017082E2LogY ^ 2)) = q11EdgeS005G017082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 2 q11EdgeS005G017082E2LogP2 q11EdgeS005G017082E2LogP3 q11EdgeS005G017082E2LogP2_exact hBridge19
theorem q11EdgeS005G017082E2LogP4_exact : (q11EdgeS005G017082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082E2LogP4 := by
  have hBridge1 : q11EdgeS005G017082E2LogP4 = N3.frac (588004933766488604980610933318799583927551770208401869623312654533713158695973267841) (13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681) := by simp only [q11EdgeS005G017082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E2LogP3 = N3.frac (671484090842125154971113233572507743422074721060081262322452769) (217789433867269770840517396134483476574577193044841680601482789325089) := by simp only [q11EdgeS005G017082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge10 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge9.trans hBridge8
  have hInt11 : (217789433867269770840517396134483476574577193044841680601482789325089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (671484090842125154971113233572507743422074721060081262322452769 : Int) * (875679620389898990689 : Int) * (13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681 : Int) = (588004933766488604980610933318799583927551770208401869623312654533713158695973267841 : Int) * 217789433867269770840517396134483476574577193044841680601482789325089 * 60165232871644553720929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E2LogP3 * (q11EdgeS005G017082E2LogY ^ 2)) = N3.frac (588004933766488604980610933318799583927551770208401869623312654533713158695973267841) (13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (588004933766488604980610933318799583927551770208401869623312654533713158695973267841 : Int) * 13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681 = (588004933766488604980610933318799583927551770208401869623312654533713158695973267841 : Int) * 13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E2LogP3 * (q11EdgeS005G017082E2LogY ^ 2)) = q11EdgeS005G017082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 3 q11EdgeS005G017082E2LogP3 q11EdgeS005G017082E2LogP4 q11EdgeS005G017082E2LogP3_exact hBridge19
theorem q11EdgeS005G017082E2LogP5_exact : (q11EdgeS005G017082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082E2LogP5 := by
  have hBridge1 : q11EdgeS005G017082E2LogP5 = N3.frac (514903937188026440539457691750011579825434880508846251702083116617103388623265667212163160959730962132449) (788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649) := by simp only [q11EdgeS005G017082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E2LogP4 = N3.frac (588004933766488604980610933318799583927551770208401869623312654533713158695973267841) (13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681) := by simp only [q11EdgeS005G017082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge10 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge9.trans hBridge8
  have hInt11 : (13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (588004933766488604980610933318799583927551770208401869623312654533713158695973267841 : Int) * (875679620389898990689 : Int) * (788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649 : Int) = (514903937188026440539457691750011579825434880508846251702083116617103388623265667212163160959730962132449 : Int) * 13103352005607916857576703641659250232925145824022032995657208412024008098454758915564087681 * 60165232871644553720929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E2LogP4 * (q11EdgeS005G017082E2LogY ^ 2)) = N3.frac (514903937188026440539457691750011579825434880508846251702083116617103388623265667212163160959730962132449) (788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (514903937188026440539457691750011579825434880508846251702083116617103388623265667212163160959730962132449 : Int) * 788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649 = (514903937188026440539457691750011579825434880508846251702083116617103388623265667212163160959730962132449 : Int) * 788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E2LogP4 * (q11EdgeS005G017082E2LogY ^ 2)) = q11EdgeS005G017082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 4 q11EdgeS005G017082E2LogP4 q11EdgeS005G017082E2LogP5 q11EdgeS005G017082E2LogP4_exact hBridge19
theorem q11EdgeS005G017082E2LogP6_exact : (q11EdgeS005G017082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082E2LogP6 := by
  have hBridge1 : q11EdgeS005G017082E2LogP6 = N3.frac (450890884254075387412948668499907101909883679576731307049798969042203836338129697922366505076344621104964280697804744235767361) (47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921) := by simp only [q11EdgeS005G017082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E2LogP5 = N3.frac (514903937188026440539457691750011579825434880508846251702083116617103388623265667212163160959730962132449) (788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649) := by simp only [q11EdgeS005G017082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge10 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge9.trans hBridge8
  have hInt11 : (788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (514903937188026440539457691750011579825434880508846251702083116617103388623265667212163160959730962132449 : Int) * (875679620389898990689 : Int) * (47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921 : Int) = (450890884254075387412948668499907101909883679576731307049798969042203836338129697922366505076344621104964280697804744235767361 : Int) * 788366224816531029949165973030194056373460164407063013707365002999034629866071379177016206286221831796753760775649 * 60165232871644553720929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E2LogP5 * (q11EdgeS005G017082E2LogY ^ 2)) = N3.frac (450890884254075387412948668499907101909883679576731307049798969042203836338129697922366505076344621104964280697804744235767361) (47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (450890884254075387412948668499907101909883679576731307049798969042203836338129697922366505076344621104964280697804744235767361 : Int) * 47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921 = (450890884254075387412948668499907101909883679576731307049798969042203836338129697922366505076344621104964280697804744235767361 : Int) * 47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E2LogP5 * (q11EdgeS005G017082E2LogY ^ 2)) = q11EdgeS005G017082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2LogY ^ 2) 5 q11EdgeS005G017082E2LogP5 q11EdgeS005G017082E2LogP6 q11EdgeS005G017082E2LogP5_exact hBridge19
def q11EdgeS005G017082E2LogPositive : QI := ⟨((1257652971393 : Rat) / 1099511627776), ((157206621425 : Rat) / 137438953472)⟩
theorem q11EdgeS005G017082E2LogPositive_exact : logPos q11EdgeS005G017082E2LogArgument q11EdgeS005G017082E2LogK = q11EdgeS005G017082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082E2LogArgument q11EdgeS005G017082E2LogK q11EdgeS005G017082E2LogDown q11EdgeS005G017082E2LogUp q11EdgeS005G017082E2LogY q11EdgeS005G017082E2LogH0 q11EdgeS005G017082E2LogP6 q11EdgeS005G017082E2LogPositive
    q11EdgeS005G017082E2LogDown_exact q11EdgeS005G017082E2LogUp_exact q11EdgeS005G017082E2LogY_exact q11EdgeS005G017082E2LogH0_exact q11EdgeS005G017082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E2LogDown = N3.frac (107847069105) (137438953472) := by simp only [q11EdgeS005G017082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082E2LogUp = N3.frac (862776552841) (1099511627776) := by simp only [q11EdgeS005G017082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082E2LogY = N3.frac (-29591884367) (245286022577) := by simp only [q11EdgeS005G017082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082E2LogH0 = N3.frac (2745058780587520978803702660888467397676587422593468082369960030308789029974541617896460322683057840680333099542991852) (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785) := by simp only [q11EdgeS005G017082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082E2LogP6 = N3.frac (450890884254075387412948668499907101909883679576731307049798969042203836338129697922366505076344621104964280697804744235767361) (47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921) := by simp only [q11EdgeS005G017082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (107847069105 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (245286022577 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-29591884367 : Int) * 1 < (0 : Int) * 245286022577 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G017082E2LogY) = N3.frac (29591884367) (245286022577) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29591884367) (245286022577))
  have hInt18 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-29591884367 : Int) * (2745058780587520978803702660888467397676587422593468082369960030308789029974541617896460322683057840680333099542991852 : Int) * (670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945 : Int) = (-81231462015763945127945827132461740715894979472552470742997088531309500278804732510621151647440554811385125692718915429607177684 : Int) * 245286022577 * 2731688968989280018773860096549622405334039469670473342496019735391654992485937328848361154781758647175751781087623785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogH0) = N3.frac (-81231462015763945127945827132461740715894979472552470742997088531309500278804732510621151647440554811385125692718915429607177684) (670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-81231462015763945127945827132461740715894979472552470742997088531309500278804732510621151647440554811385125692718915429607177684 : Int) * (670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945 : Int) = (-162462924031527890255891654264923481431789958945104941485994177062619000557609465021242303294881109622770251385437830859214355368 : Int) * 1 * 670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogH0)) = N3.frac (-162462924031527890255891654264923481431789958945104941485994177062619000557609465021242303294881109622770251385437830859214355368) (670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11634464879339173630082683338576437642845977055117885398033026669112178713415564982722184202119505111306865512380886156955205136125554110513323282417 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29591884367 : Int) * (450890884254075387412948668499907101909883679576731307049798969042203836338129697922366505076344621104964280697804744235767361 : Int) * (11634464879339173630082683338576437642845977055117885398033026669112178713415564982722184202119505111306865512380886156955205136125554110513323282417 : Int) = (13342710908980979912824704276755866309959362700455112342046423002492708667761726733967309761213108534780530764074768062168837532224745487 : Int) * 245286022577 * 47432237504225873050949289675294654581666138975895345593486009005726186537900457084968422962531167234333402080981659673329397892124857921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) = N3.frac (13342710908980979912824704276755866309959362700455112342046423002492708667761726733967309761213108534780530764074768062168837532224745487) (11634464879339173630082683338576437642845977055117885398033026669112178713415564982722184202119505111306865512380886156955205136125554110513323282417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (245286022577 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-29591884367 : Int) * (-29591884367 : Int) * (60165232871644553720929 : Int) = (875679620389898990689 : Int) * 245286022577 * 245286022577 := by decide +kernel
  have hBridge37 : (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) = N3.frac (875679620389898990689) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G017082E2LogY ^ 2) = (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogY) := pow_two q11EdgeS005G017082E2LogY
  have hBridge39 : (q11EdgeS005G017082E2LogY ^ 2) = N3.frac (875679620389898990689) (60165232871644553720929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 60165232871644553720929 - (875679620389898990689 : Int) * 1) * (60165232871644553720929 : Int) = (59289553251254654730240 : Int) * 1 * 60165232871644553720929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2)) = N3.frac (59289553251254654730240) (60165232871644553720929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11634464879339173630082683338576437642845977055117885398033026669112178713415564982722184202119505111306865512380886156955205136125554110513323282417 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (60165232871644553720929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (11465130143932857243627536865075565243277198678687765709844832063779732838537656438035269456076374673480456410148738423722956253411200673198395883520 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (59289553251254654730240 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (13342710908980979912824704276755866309959362700455112342046423002492708667761726733967309761213108534780530764074768062168837532224745487 : Int) * 60165232871644553720929 * (11465130143932857243627536865075565243277198678687765709844832063779732838537656438035269456076374673480456410148738423722956253411200673198395883520 : Int) = (13342710908980979912824704276755866309959362700455112342046423002492708667761726733967309761213108534780530764074768062168837532224745487 : Int) * 11634464879339173630082683338576437642845977055117885398033026669112178713415564982722184202119505111306865512380886156955205136125554110513323282417 * (59289553251254654730240 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) / ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2))) = N3.frac (13342710908980979912824704276755866309959362700455112342046423002492708667761726733967309761213108534780530764074768062168837532224745487) (11465130143932857243627536865075565243277198678687765709844832063779732838537656438035269456076374673480456410148738423722956253411200673198395883520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11465130143932857243627536865075565243277198678687765709844832063779732838537656438035269456076374673480456410148738423722956253411200673198395883520 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5732565071966428621813768432537782621638599339343882854922416031889866419268828219017634728038187336740228205074369211861478126705600336599197941760 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (13342710908980979912824704276755866309959362700455112342046423002492708667761726733967309761213108534780530764074768062168837532224745487 : Int) * (5732565071966428621813768432537782621638599339343882854922416031889866419268828219017634728038187336740228205074369211861478126705600336599197941760 : Int) = (13342710908980979912824704276755866309959362700455112342046423002492708667761726733967309761213108534780530764074768062168837532224745487 : Int) * 1 * 11465130143932857243627536865075565243277198678687765709844832063779732838537656438035269456076374673480456410148738423722956253411200673198395883520 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) / ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2)))) = N3.frac (13342710908980979912824704276755866309959362700455112342046423002492708667761726733967309761213108534780530764074768062168837532224745487) (5732565071966428621813768432537782621638599339343882854922416031889866419268828219017634728038187336740228205074369211861478126705600336599197941760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G017082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G017082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G017082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G017082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((862776552841 : Int) * 137438953472 - (107847069105 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G017082E2LogUp - q11EdgeS005G017082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (862776552840 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (107847069105 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (862776552840 : Int) = (1 : Int) * 1099511627776 * (107847069105 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082E2LogUp - q11EdgeS005G017082E2LogDown) / q11EdgeS005G017082E2LogDown) = N3.frac (1) (862776552840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5732565071966428621813768432537782621638599339343882854922416031889866419268828219017634728038187336740228205074369211861478126705600336599197941760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-162462924031527890255891654264923481431789958945104941485994177062619000557609465021242303294881109622770251385437830859214355368 : Int) * 5732565071966428621813768432537782621638599339343882854922416031889866419268828219017634728038187336740228205074369211861478126705600336599197941760 - (13342710908980979912824704276755866309959362700455112342046423002492708667761726733967309761213108534780530764074768062168837532224745487 : Int) * 670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945) * (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 : Int) = (-321078472860475913030362026365689587607194669443639190616225037800102017946338385929368420051213164531788213198182010113347146878908257485029700738441 : Int) * 670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945 * 5732565071966428621813768432537782621638599339343882854922416031889866419268828219017634728038187336740228205074369211861478126705600336599197941760 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) / ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2))))) = N3.frac (-321078472860475913030362026365689587607194669443639190616225037800102017946338385929368420051213164531788213198182010113347146878908257485029700738441) (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G017082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-321078472860475913030362026365689587607194669443639190616225037800102017946338385929368420051213164531788213198182010113347146878908257485029700738441 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560) * (126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000 : Int) = (144451499519168946864842690386860633626030528696347782626012466155493244373344598433001604123466304054179408366735217210644985700632169218683418850158097338631508679 : Int) * 1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) / ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2))))) + ((q11EdgeS005G017082E2LogK : Rat) * L2.lo)) = N3.frac (144451499519168946864842690386860633626030528696347782626012466155493244373344598433001604123466304054179408366735217210644985700632169218683418850158097338631508679) (126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5732565071966428621813768432537782621638599339343882854922416031889866419268828219017634728038187336740228205074369211861478126705600336599197941760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-162462924031527890255891654264923481431789958945104941485994177062619000557609465021242303294881109622770251385437830859214355368 : Int) * 5732565071966428621813768432537782621638599339343882854922416031889866419268828219017634728038187336740228205074369211861478126705600336599197941760 + (13342710908980979912824704276755866309959362700455112342046423002492708667761726733967309761213108534780530764074768062168837532224745487 : Int) * 670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945) * (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 : Int) = (-321078472854311580590412813645964574231333459208437965048614775898076570519186754524862502300120267422107757055113404900344604034186254545141868323447 : Int) * 670045122120846391555940031499710081115590250584200831037755350347915052424300388998906187621248243038916428662806849342792193945 * 5732565071966428621813768432537782621638599339343882854922416031889866419268828219017634728038187336740228205074369211861478126705600336599197941760 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) / ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2))))) = N3.frac (-321078472854311580590412813645964574231333459208437965048614775898076570519186754524862502300120267422107757055113404900344604034186254545141868323447) (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (862776552840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-321078472854311580590412813645964574231333459208437965048614775898076570519186754524862502300120267422107757055113404900344604034186254545141868323447 : Int) * 862776552840 + (1 : Int) * 1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560) * (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 : Int) = (-321078472852776742251024354226459308636758278071439049143550462584154874001323651926489971267357397952451596394553615184939872071790472376439007404663 : Int) * 1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 * 862776552840 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) / ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2))))) + ((q11EdgeS005G017082E2LogUp - q11EdgeS005G017082E2LogDown) / q11EdgeS005G017082E2LogDown)) = N3.frac (-321078472852776742251024354226459308636758278071439049143550462584154874001323651926489971267357397952451596394553615184939872071790472376439007404663) (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G017082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-321078472852776742251024354226459308636758278071439049143550462584154874001323651926489971267357397952451596394553615184939872071790472376439007404663 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560) * (126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000 : Int) = (144451499519903197008083248744335796989841483018021423548928078196082006449149202983326193573306655656402114593845320577304270314991275633904699542098022280219798841 : Int) * 1324222531624245011638980507916227785598516447388436939487078103366559142851099318593073622176821274786992715372179287940001447268993677754414724546560 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) / ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2))))) + ((q11EdgeS005G017082E2LogUp - q11EdgeS005G017082E2LogDown) / q11EdgeS005G017082E2LogDown)) + ((q11EdgeS005G017082E2LogK : Rat) * L2.hi)) = N3.frac (144451499519903197008083248744335796989841483018021423548928078196082006449149202983326193573306655656402114593845320577304270314991275633904699542098022280219798841) (126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1257652971393 : Int) * 126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000 ≤ (144451499519168946864842690386860633626030528696347782626012466155493244373344598433001604123466304054179408366735217210644985700632169218683418850158097338631508679 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (144451499519168946864842690386860633626030528696347782626012466155493244373344598433001604123466304054179408366735217210644985700632169218683418850158097338631508679 : Int) * 1099511627776 < ((1257652971393 : Int)+1) * 126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) / ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2))))) + ((q11EdgeS005G017082E2LogK : Rat) * L2.lo))) = N3.frac (1257652971393) 1099511627776 := root129_rdn_cert (1257652971393 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1257652971400 : Int)-1) * 126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000 < (144451499519903197008083248744335796989841483018021423548928078196082006449149202983326193573306655656402114593845320577304270314991275633904699542098022280219798841 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (144451499519903197008083248744335796989841483018021423548928078196082006449149202983326193573306655656402114593845320577304270314991275633904699542098022280219798841 : Int) * 1099511627776 ≤ (1257652971400 : Int) * 126287701761650563396356631080267695007182736147731489132602510773330606732473308429057466714555861929606696641176155847549576498889320159379456000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) / ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2))))) + ((q11EdgeS005G017082E2LogUp - q11EdgeS005G017082E2LogDown) / q11EdgeS005G017082E2LogDown)) + ((q11EdgeS005G017082E2LogK : Rat) * L2.hi))) = N3.frac (1257652971400) 1099511627776 := root129_rup_cert (1257652971400 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G017082E2LogPositive.lo = N3.frac (1257652971393) (1099511627776) := by simp only [q11EdgeS005G017082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G017082E2LogPositive.hi = N3.frac (157206621425) (137438953472) := by simp only [q11EdgeS005G017082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1257652971393 : Int) * 1099511627776 = (1257652971393 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) / ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2))))) + ((q11EdgeS005G017082E2LogK : Rat) * L2.lo))) = q11EdgeS005G017082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1257652971400 : Int) * 137438953472 = (157206621425 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G017082E2LogY * q11EdgeS005G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082E2LogY) * q11EdgeS005G017082E2LogP6) / ((1 : Rat) - (q11EdgeS005G017082E2LogY ^ 2))))) + ((q11EdgeS005G017082E2LogUp - q11EdgeS005G017082E2LogDown) / q11EdgeS005G017082E2LogDown)) + ((q11EdgeS005G017082E2LogK : Rat) * L2.hi))) = q11EdgeS005G017082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G017082E2LogValue : QI := ⟨((1257652971393 : Rat) / 1099511627776), ((157206621425 : Rat) / 137438953472)⟩
theorem q11EdgeS005G017082E2LogValue_exact : logI q11EdgeS005G017082E2LogArgument = q11EdgeS005G017082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082E2LogArgument q11EdgeS005G017082E2LogK q11EdgeS005G017082E2LogPositive q11EdgeS005G017082E2LogValue q11EdgeS005G017082E2LogK_exact q11EdgeS005G017082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E2LogArgument = N3.frac (64758912273831372048002784247761240010953761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (64758912273831372048002784247761240010953761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082E2LogPositive.lo = N3.frac (1257652971393) (1099511627776) := by simp only [q11EdgeS005G017082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082E2LogPositive.hi = N3.frac (157206621425) (137438953472) := by simp only [q11EdgeS005G017082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082E2LogValue.lo = N3.frac (1257652971393) (1099511627776) := by simp only [q11EdgeS005G017082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082E2LogValue.hi = N3.frac (157206621425) (137438953472) := by simp only [q11EdgeS005G017082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1257652971393 : Int) * 1099511627776 = (1257652971393 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082E2LogPositive.lo = q11EdgeS005G017082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (157206621425 : Int) * 137438953472 = (157206621425 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082E2LogPositive.hi = q11EdgeS005G017082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082E2AtanMagnitude : Rat := ((6570984475290925854319 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082E2AtanReduced : Rat := ((4645543595675000000000 : Rat) / 6570984475290925854319)
def q11EdgeS005G017082E2AtanRatio : Rat := ((-1130779043172777562957 : Rat) / 40220568688188703417276)
def q11EdgeS005G017082E2AtanDown : Rat := ((-30912161289 : Rat) / 1099511627776)
def q11EdgeS005G017082E2AtanUp : Rat := ((-3864020161 : Rat) / 137438953472)
def q11EdgeS005G017082E2AtanIndex : Nat := 3
theorem q11EdgeS005G017082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082E2AtanArgument = q11EdgeS005G017082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082E2AtanArgument = N3.frac (-6570984475290925854319) (4645543595675000000000) := by simp only [q11EdgeS005G017082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-6570984475290925854319 : Int) * 1 < (0 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G017082E2AtanArgument) = N3.frac (6570984475290925854319) (4645543595675000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-6570984475290925854319) (4645543595675000000000))
  have hBridge8 : q11EdgeS005G017082E2AtanMagnitude = N3.frac (6570984475290925854319) (4645543595675000000000) := by simp only [q11EdgeS005G017082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6570984475290925854319 : Int) * 4645543595675000000000 = (6570984475290925854319 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G017082E2AtanArgument) = q11EdgeS005G017082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G017082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082E2AtanMagnitude = q11EdgeS005G017082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G017082E2AtanMagnitude = N3.frac (6570984475290925854319) (4645543595675000000000) := by simp only [q11EdgeS005G017082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4645543595675000000000 < (6570984475290925854319 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G017082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6570984475290925854319 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6570984475290925854319 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4645543595675000000000 * (6570984475290925854319 : Int) = (4645543595675000000000 : Int) * 1 * (6570984475290925854319 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G017082E2AtanMagnitude) = N3.frac (4645543595675000000000) (6570984475290925854319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G017082E2AtanReduced = N3.frac (4645543595675000000000) (6570984475290925854319) := by simp only [q11EdgeS005G017082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (6570984475290925854319 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (6570984475290925854319 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4645543595675000000000 : Int) * 6570984475290925854319 = (4645543595675000000000 : Int) * 6570984475290925854319 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G017082E2AtanMagnitude) = q11EdgeS005G017082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G017082E2AtanIndex_exact : atIdx q11EdgeS005G017082E2AtanReduced = q11EdgeS005G017082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G017082E2AtanReduced = N3.frac (4645543595675000000000) (6570984475290925854319) := by simp only [q11EdgeS005G017082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (6570984475290925854319 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 6570984475290925854319 ≤ (4645543595675000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (6570984475290925854319 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 6570984475290925854319 ≤ (4645543595675000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (6570984475290925854319 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 6570984475290925854319 ≤ (4645543595675000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G017082E2AtanIndex]
theorem q11EdgeS005G017082E2AtanRatio_exact : (q11EdgeS005G017082E2AtanReduced - (q11EdgeS005G017082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082E2AtanReduced * ((q11EdgeS005G017082E2AtanIndex : Rat) / 4)) = q11EdgeS005G017082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G017082E2AtanReduced = N3.frac (4645543595675000000000) (6570984475290925854319) := by simp only [q11EdgeS005G017082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G017082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G017082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G017082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6570984475290925854319 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26283937901163703417276 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4645543595675000000000 : Int) * 4 - (3 : Int) * 6570984475290925854319) * (26283937901163703417276 : Int) = (-1130779043172777562957 : Int) * 6570984475290925854319 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082E2AtanReduced - ((q11EdgeS005G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1130779043172777562957) (26283937901163703417276) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6570984475290925854319 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6570984475290925854319 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4645543595675000000000 : Int) * (3 : Int) * (6570984475290925854319 : Int) = (3484157696756250000000 : Int) * 6570984475290925854319 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082E2AtanReduced * ((q11EdgeS005G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (3484157696756250000000) (6570984475290925854319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6570984475290925854319 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6570984475290925854319 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 6570984475290925854319 + (3484157696756250000000 : Int) * 1) * (6570984475290925854319 : Int) = (10055142172047175854319 : Int) * 1 * 6570984475290925854319 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082E2AtanReduced * ((q11EdgeS005G017082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10055142172047175854319) (6570984475290925854319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26283937901163703417276 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6570984475290925854319 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40220568688188703417276 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10055142172047175854319 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1130779043172777562957 : Int) * 6570984475290925854319 * (40220568688188703417276 : Int) = (-1130779043172777562957 : Int) * 26283937901163703417276 * (10055142172047175854319 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082E2AtanReduced - ((q11EdgeS005G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082E2AtanReduced * ((q11EdgeS005G017082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1130779043172777562957) (40220568688188703417276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082E2AtanRatio = N3.frac (-1130779043172777562957) (40220568688188703417276) := by simp only [q11EdgeS005G017082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (40220568688188703417276 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (40220568688188703417276 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1130779043172777562957 : Int) * 40220568688188703417276 = (-1130779043172777562957 : Int) * 40220568688188703417276 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082E2AtanReduced - ((q11EdgeS005G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082E2AtanReduced * ((q11EdgeS005G017082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082E2AtanDown_exact : rdn q11EdgeS005G017082E2AtanRatio = q11EdgeS005G017082E2AtanDown := by
  have hBridge1 : q11EdgeS005G017082E2AtanRatio = N3.frac (-1130779043172777562957) (40220568688188703417276) := by simp only [q11EdgeS005G017082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (40220568688188703417276 : Nat) := by decide +kernel
  have hInt3 : (-30912161289 : Int) * 40220568688188703417276 ≤ (-1130779043172777562957 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1130779043172777562957 : Int) * 1099511627776 < ((-30912161289 : Int)+1) * 40220568688188703417276 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082E2AtanRatio) = N3.frac (-30912161289) 1099511627776 := root129_rdn_cert (-30912161289 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-30912161289 : Int) * 1099511627776 = (-30912161289 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082E2AtanRatio) = q11EdgeS005G017082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082E2AtanUp_exact : rup q11EdgeS005G017082E2AtanRatio = q11EdgeS005G017082E2AtanUp := by
  have hBridge1 : q11EdgeS005G017082E2AtanRatio = N3.frac (-1130779043172777562957) (40220568688188703417276) := by simp only [q11EdgeS005G017082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (40220568688188703417276 : Nat) := by decide +kernel
  have hInt3 : ((-30912161288 : Int)-1) * 40220568688188703417276 < (-1130779043172777562957 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1130779043172777562957 : Int) * 1099511627776 ≤ (-30912161288 : Int) * 40220568688188703417276 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082E2AtanRatio) = N3.frac (-30912161288) 1099511627776 := root129_rup_cert (-30912161288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082E2AtanUp = N3.frac (-3864020161) (137438953472) := by simp only [q11EdgeS005G017082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-30912161288 : Int) * 137438953472 = (-3864020161 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082E2AtanRatio) = q11EdgeS005G017082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082E2AtanH0 : Rat := ((993904390230163566724327584608256707548027191812373916921835097795595806853268176035619043816788773580471376283712190916397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G017082E2AtanH1 : Rat := ((821965224329611027314239502039469498449753484988003636832220975295403358775705098503856190246058409 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G017082E2AtanH2 : Rat := ((135970460652764335463065024247279545694358015434966484209952146315264664077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G017082E2AtanH3 : Rat := ((16066640996913581520560563183141673610176061938535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G017082E2AtanH4 : Rat := ((13289583960320906570494247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G017082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082E2AtanP1 : Rat := ((955561715557150141521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G017082E2AtanP2 : Rat := ((913098192238523914799015217226870328193441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G017082E2AtanP3 : Rat := ((872521675047576388122123724202820029440520694228206369413963761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G017082E2AtanP4 : Rat := ((833748308669260374760379334391732971539207197379774970972305102997993630274715420481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G017082E2AtanP5 : Rat := ((796697964174870799655543599802065682726048826814072432796654487184367890011305620818384731543990171891601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G017082E2AtanP6 : Rat := ((761294073427828484711794505504112099010255774843148628950009883523340911520244819157082506532935663614242762762153613421265121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G017082E2AtanH6_exact : hsum (-q11EdgeS005G017082E2AtanDown ^ 2) 6 0 = q11EdgeS005G017082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge8 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (-955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082E2AtanH5_exact : hsum (-q11EdgeS005G017082E2AtanDown ^ 2) 5 1 = q11EdgeS005G017082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge8 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (-955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-955561715557150141521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH6)) = q11EdgeS005G017082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E2AtanDown ^ 2) 5 0 q11EdgeS005G017082E2AtanH6 q11EdgeS005G017082E2AtanH5 q11EdgeS005G017082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_747a44cecbe0804c : q11EdgeS005G017082E2AtanH4 = N3.frac (13289583960320906570494247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanH4_exact : hsum (-q11EdgeS005G017082E2AtanDown ^ 2) 4 2 = q11EdgeS005G017082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge8 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (-955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E2AtanH4 = N3.frac (13289583960320906570494247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_747a44cecbe0804c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-955561715557150141521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-955561715557150141521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH5) = N3.frac (-955561715557150141521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-955561715557150141521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289583960320906570494247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH5)) = N3.frac (13289583960320906570494247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289583960320906570494247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289583960320906570494247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH5)) = q11EdgeS005G017082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E2AtanDown ^ 2) 4 1 q11EdgeS005G017082E2AtanH5 q11EdgeS005G017082E2AtanH4 q11EdgeS005G017082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e9c26fe0bcf62853 : q11EdgeS005G017082E2AtanH3 = N3.frac (16066640996913581520560563183141673610176061938535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanH3_exact : hsum (-q11EdgeS005G017082E2AtanDown ^ 2) 3 3 = q11EdgeS005G017082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge8 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (-955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E2AtanH3 = N3.frac (16066640996913581520560563183141673610176061938535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9c26fe0bcf62853
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E2AtanH4 = N3.frac (13289583960320906570494247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_747a44cecbe0804c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-955561715557150141521 : Int) * (13289583960320906570494247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1411001960907225668567139533919943719885147743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH4) = N3.frac (-1411001960907225668567139533919943719885147743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1411001960907225668567139533919943719885147743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16066640996913581520560563183141673610176061938535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH4)) = N3.frac (16066640996913581520560563183141673610176061938535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16066640996913581520560563183141673610176061938535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16066640996913581520560563183141673610176061938535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH4)) = q11EdgeS005G017082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E2AtanDown ^ 2) 3 2 q11EdgeS005G017082E2AtanH4 q11EdgeS005G017082E2AtanH3 q11EdgeS005G017082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0dadbc98c2b82ece : q11EdgeS005G017082E2AtanH2 = N3.frac (135970460652764335463065024247279545694358015434966484209952146315264664077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanH2_exact : hsum (-q11EdgeS005G017082E2AtanDown ^ 2) 2 4 = q11EdgeS005G017082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge8 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (-955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E2AtanH2 = N3.frac (135970460652764335463065024247279545694358015434966484209952146315264664077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0dadbc98c2b82ece
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E2AtanH3 = N3.frac (16066640996913581520560563183141673610176061938535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9c26fe0bcf62853
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-955561715557150141521 : Int) * (16066640996913581520560563183141673610176061938535 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-15352667034251582969776661985036004871648924891235113082306236853411735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH3) = N3.frac (-15352667034251582969776661985036004871648924891235113082306236853411735) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-15352667034251582969776661985036004871648924891235113082306236853411735 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135970460652764335463065024247279545694358015434966484209952146315264664077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH3)) = N3.frac (135970460652764335463065024247279545694358015434966484209952146315264664077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135970460652764335463065024247279545694358015434966484209952146315264664077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135970460652764335463065024247279545694358015434966484209952146315264664077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH3)) = q11EdgeS005G017082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E2AtanDown ^ 2) 2 3 q11EdgeS005G017082E2AtanH3 q11EdgeS005G017082E2AtanH2 q11EdgeS005G017082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d14f876c35a08df6 : q11EdgeS005G017082E2AtanH1 = N3.frac (821965224329611027314239502039469498449753484988003636832220975295403358775705098503856190246058409) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanH1_exact : hsum (-q11EdgeS005G017082E2AtanDown ^ 2) 1 5 = q11EdgeS005G017082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge8 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (-955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E2AtanH1 = N3.frac (821965224329611027314239502039469498449753484988003636832220975295403358775705098503856190246058409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d14f876c35a08df6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E2AtanH2 = N3.frac (135970460652764335463065024247279545694358015434966484209952146315264664077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0dadbc98c2b82ece
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-955561715557150141521 : Int) * (135970460652764335463065024247279545694358015434966484209952146315264664077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-129928166646451469281284945269355224095918706435893199130014572050411883280504418328071074841117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH2) = N3.frac (-129928166646451469281284945269355224095918706435893199130014572050411883280504418328071074841117) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-129928166646451469281284945269355224095918706435893199130014572050411883280504418328071074841117 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821965224329611027314239502039469498449753484988003636832220975295403358775705098503856190246058409 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH2)) = N3.frac (821965224329611027314239502039469498449753484988003636832220975295403358775705098503856190246058409) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821965224329611027314239502039469498449753484988003636832220975295403358775705098503856190246058409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821965224329611027314239502039469498449753484988003636832220975295403358775705098503856190246058409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH2)) = q11EdgeS005G017082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E2AtanDown ^ 2) 1 4 q11EdgeS005G017082E2AtanH2 q11EdgeS005G017082E2AtanH1 q11EdgeS005G017082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f5ded31f483dc066 : q11EdgeS005G017082E2AtanH0 = N3.frac (993904390230163566724327584608256707548027191812373916921835097795595806853268176035619043816788773580471376283712190916397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanH0_exact : hsum (-q11EdgeS005G017082E2AtanDown ^ 2) 0 6 = q11EdgeS005G017082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge8 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (-955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E2AtanH0 = N3.frac (993904390230163566724327584608256707548027191812373916921835097795595806853268176035619043816788773580471376283712190916397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5ded31f483dc066
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E2AtanH1 = N3.frac (821965224329611027314239502039469498449753484988003636832220975295403358775705098503856190246058409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d14f876c35a08df6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-955561715557150141521 : Int) * (821965224329611027314239502039469498449753484988003636832220975295403358775705098503856190246058409 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-261812833296240293201296612902864068909538426877135517968754472553527623215683896794417196064291522351344925795594033363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH1) = N3.frac (-261812833296240293201296612902864068909538426877135517968754472553527623215683896794417196064291522351344925795594033363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-261812833296240293201296612902864068909538426877135517968754472553527623215683896794417196064291522351344925795594033363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993904390230163566724327584608256707548027191812373916921835097795595806853268176035619043816788773580471376283712190916397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH1)) = N3.frac (993904390230163566724327584608256707548027191812373916921835097795595806853268176035619043816788773580471376283712190916397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993904390230163566724327584608256707548027191812373916921835097795595806853268176035619043816788773580471376283712190916397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993904390230163566724327584608256707548027191812373916921835097795595806853268176035619043816788773580471376283712190916397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082E2AtanDown ^ 2)) * q11EdgeS005G017082E2AtanH1)) = q11EdgeS005G017082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E2AtanDown ^ 2) 0 5 q11EdgeS005G017082E2AtanH1 q11EdgeS005G017082E2AtanH0 q11EdgeS005G017082E2AtanH1_exact hBridge33
theorem q11EdgeS005G017082E2AtanP0_exact : (q11EdgeS005G017082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G017082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_def4ed5c13cf02f1 : q11EdgeS005G017082E2AtanP1 = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanP1_exact : (q11EdgeS005G017082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G017082E2AtanP1 = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_def4ed5c13cf02f1
  have hBridge2 : q11EdgeS005G017082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge10 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (955561715557150141521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E2AtanP0 * (q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (955561715557150141521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (955561715557150141521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E2AtanP0 * (q11EdgeS005G017082E2AtanDown ^ 2)) = q11EdgeS005G017082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2AtanDown ^ 2) 0 q11EdgeS005G017082E2AtanP0 q11EdgeS005G017082E2AtanP1 q11EdgeS005G017082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_623c23369c60906a : q11EdgeS005G017082E2AtanP2 = N3.frac (913098192238523914799015217226870328193441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanP2_exact : (q11EdgeS005G017082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G017082E2AtanP2 = N3.frac (913098192238523914799015217226870328193441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_623c23369c60906a
  have hBridge2 : q11EdgeS005G017082E2AtanP1 = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_def4ed5c13cf02f1
  have hBridge3 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge10 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (955561715557150141521 : Int) * (955561715557150141521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (913098192238523914799015217226870328193441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E2AtanP1 * (q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (913098192238523914799015217226870328193441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (913098192238523914799015217226870328193441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (913098192238523914799015217226870328193441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E2AtanP1 * (q11EdgeS005G017082E2AtanDown ^ 2)) = q11EdgeS005G017082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2AtanDown ^ 2) 1 q11EdgeS005G017082E2AtanP1 q11EdgeS005G017082E2AtanP2 q11EdgeS005G017082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9a5c8cd3200b9d1f : q11EdgeS005G017082E2AtanP3 = N3.frac (872521675047576388122123724202820029440520694228206369413963761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanP3_exact : (q11EdgeS005G017082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G017082E2AtanP3 = N3.frac (872521675047576388122123724202820029440520694228206369413963761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a5c8cd3200b9d1f
  have hBridge2 : q11EdgeS005G017082E2AtanP2 = N3.frac (913098192238523914799015217226870328193441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_623c23369c60906a
  have hBridge3 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge10 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (913098192238523914799015217226870328193441 : Int) * (955561715557150141521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (872521675047576388122123724202820029440520694228206369413963761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E2AtanP2 * (q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (872521675047576388122123724202820029440520694228206369413963761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (872521675047576388122123724202820029440520694228206369413963761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (872521675047576388122123724202820029440520694228206369413963761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E2AtanP2 * (q11EdgeS005G017082E2AtanDown ^ 2)) = q11EdgeS005G017082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2AtanDown ^ 2) 2 q11EdgeS005G017082E2AtanP2 q11EdgeS005G017082E2AtanP3 q11EdgeS005G017082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a455f7a675cc88a0 : q11EdgeS005G017082E2AtanP4 = N3.frac (833748308669260374760379334391732971539207197379774970972305102997993630274715420481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanP4_exact : (q11EdgeS005G017082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G017082E2AtanP4 = N3.frac (833748308669260374760379334391732971539207197379774970972305102997993630274715420481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a455f7a675cc88a0
  have hBridge2 : q11EdgeS005G017082E2AtanP3 = N3.frac (872521675047576388122123724202820029440520694228206369413963761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a5c8cd3200b9d1f
  have hBridge3 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge10 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (872521675047576388122123724202820029440520694228206369413963761 : Int) * (955561715557150141521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (833748308669260374760379334391732971539207197379774970972305102997993630274715420481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E2AtanP3 * (q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (833748308669260374760379334391732971539207197379774970972305102997993630274715420481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (833748308669260374760379334391732971539207197379774970972305102997993630274715420481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (833748308669260374760379334391732971539207197379774970972305102997993630274715420481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E2AtanP3 * (q11EdgeS005G017082E2AtanDown ^ 2)) = q11EdgeS005G017082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2AtanDown ^ 2) 3 q11EdgeS005G017082E2AtanP3 q11EdgeS005G017082E2AtanP4 q11EdgeS005G017082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7c6deca134c89eb2 : q11EdgeS005G017082E2AtanP5 = N3.frac (796697964174870799655543599802065682726048826814072432796654487184367890011305620818384731543990171891601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanP5_exact : (q11EdgeS005G017082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G017082E2AtanP5 = N3.frac (796697964174870799655543599802065682726048826814072432796654487184367890011305620818384731543990171891601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c6deca134c89eb2
  have hBridge2 : q11EdgeS005G017082E2AtanP4 = N3.frac (833748308669260374760379334391732971539207197379774970972305102997993630274715420481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a455f7a675cc88a0
  have hBridge3 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge10 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (833748308669260374760379334391732971539207197379774970972305102997993630274715420481 : Int) * (955561715557150141521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (796697964174870799655543599802065682726048826814072432796654487184367890011305620818384731543990171891601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E2AtanP4 * (q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (796697964174870799655543599802065682726048826814072432796654487184367890011305620818384731543990171891601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (796697964174870799655543599802065682726048826814072432796654487184367890011305620818384731543990171891601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (796697964174870799655543599802065682726048826814072432796654487184367890011305620818384731543990171891601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E2AtanP4 * (q11EdgeS005G017082E2AtanDown ^ 2)) = q11EdgeS005G017082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2AtanDown ^ 2) 4 q11EdgeS005G017082E2AtanP4 q11EdgeS005G017082E2AtanP5 q11EdgeS005G017082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_613d9ca6163fe345 : q11EdgeS005G017082E2AtanP6 = N3.frac (761294073427828484711794505504112099010255774843148628950009883523340911520244819157082506532935663614242762762153613421265121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanP6_exact : (q11EdgeS005G017082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G017082E2AtanP6 = N3.frac (761294073427828484711794505504112099010255774843148628950009883523340911520244819157082506532935663614242762762153613421265121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_613d9ca6163fe345
  have hBridge2 : q11EdgeS005G017082E2AtanP5 = N3.frac (796697964174870799655543599802065682726048826814072432796654487184367890011305620818384731543990171891601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c6deca134c89eb2
  have hBridge3 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30912161289 : Int) * (-30912161289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955561715557150141521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E2AtanDown ^ 2) = (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanDown) := pow_two q11EdgeS005G017082E2AtanDown
  have hBridge10 : (q11EdgeS005G017082E2AtanDown ^ 2) = N3.frac (955561715557150141521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (796697964174870799655543599802065682726048826814072432796654487184367890011305620818384731543990171891601 : Int) * (955561715557150141521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (761294073427828484711794505504112099010255774843148628950009883523340911520244819157082506532935663614242762762153613421265121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E2AtanP5 * (q11EdgeS005G017082E2AtanDown ^ 2)) = N3.frac (761294073427828484711794505504112099010255774843148628950009883523340911520244819157082506532935663614242762762153613421265121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (761294073427828484711794505504112099010255774843148628950009883523340911520244819157082506532935663614242762762153613421265121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (761294073427828484711794505504112099010255774843148628950009883523340911520244819157082506532935663614242762762153613421265121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E2AtanP5 * (q11EdgeS005G017082E2AtanDown ^ 2)) = q11EdgeS005G017082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E2AtanDown ^ 2) 5 q11EdgeS005G017082E2AtanP5 q11EdgeS005G017082E2AtanP6 q11EdgeS005G017082E2AtanP5_exact hBridge19
def q11EdgeS005G017082E2AtanSeries : QI := ⟨((-482855280400706276569198524209127198587699666948523355234513733188115661903217181519307563713265499966566501489130373002693705613702778763644834729194065464169 : Rat) / (5005 * 2 ^ 520)), ((-482855280385081925056746384297718455172846483513480945708322702469702370417371717383549071037717881671049938142633031575717200326830476800204323918693865387159 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G017082E2AtanShifted : QI := ⟨((1008219790144263424776529316412507765072485816435807261956581814740306943183470587342662605475751021113352362033171747058861324320421710388847321780720582537307471276790418151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1008219790145753479052960523693228055659586359475581545942903053501924786169849744308144393585721137973356145149250374783585825864051307367099580900276007320837798740493432089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G017082E2AtanPositive : QI := ⟨((1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G017082E2AtanValue : QI := ⟨((-262618973793 : Rat) / 274877906944), ((-525237947585 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9661a15ba8244a6c : q11EdgeS005G017082E2AtanSeries.lo = N3.frac (-482855280400706276569198524209127198587699666948523355234513733188115661903217181519307563713265499966566501489130373002693705613702778763644834729194065464169) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08f184fcace5f126 : q11EdgeS005G017082E2AtanSeries.hi = N3.frac (-482855280385081925056746384297718455172846483513480945708322702469702370417371717383549071037717881671049938142633031575717200326830476800204323918693865387159) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanSeries_exact : atser q11EdgeS005G017082E2AtanRatio = q11EdgeS005G017082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082E2AtanRatio q11EdgeS005G017082E2AtanDown q11EdgeS005G017082E2AtanUp q11EdgeS005G017082E2AtanH0 q11EdgeS005G017082E2AtanP6 q11EdgeS005G017082E2AtanSeries
    q11EdgeS005G017082E2AtanDown_exact q11EdgeS005G017082E2AtanUp_exact q11EdgeS005G017082E2AtanH0_exact q11EdgeS005G017082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E2AtanDown = N3.frac (-30912161289) (1099511627776) := by simp only [q11EdgeS005G017082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082E2AtanUp = N3.frac (-3864020161) (137438953472) := by simp only [q11EdgeS005G017082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082E2AtanH0 = N3.frac (993904390230163566724327584608256707548027191812373916921835097795595806853268176035619043816788773580471376283712190916397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5ded31f483dc066
  have hBridge7 : q11EdgeS005G017082E2AtanP6 = N3.frac (761294073427828484711794505504112099010255774843148628950009883523340911520244819157082506532935663614242762762153613421265121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_613d9ca6163fe345
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-30912161289 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-30912161289 : Int) * (993904390230163566724327584608256707548027191812373916921835097795595806853268176035619043816788773580471376283712190916397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-30723732816640012007433927695482225224840720267061842745864452948918545935300317414383900491424532734964033204329920669263224778755733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanH0) = N3.frac (-30723732816640012007433927695482225224840720267061842745864452948918545935300317414383900491424532734964033204329920669263224778755733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G017082E2AtanDown) = N3.frac (30912161289) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30912161289) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30912161289 : Int) * (761294073427828484711794505504112099010255774843148628950009883523340911520244819157082506532935663614242762762153613421265121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23533245186160843220439462434767111457341363777095079094701920237617617853046086038550371468626503424303720960104655643072302522782100969 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G017082E2AtanDown) * q11EdgeS005G017082E2AtanP6) = N3.frac (23533245186160843220439462434767111457341363777095079094701920237617617853046086038550371468626503424303720960104655643072302522782100969) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (23533245186160843220439462434767111457341363777095079094701920237617617853046086038550371468626503424303720960104655643072302522782100969 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23533245186160843220439462434767111457341363777095079094701920237617617853046086038550371468626503424303720960104655643072302522782100969 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G017082E2AtanDown) * q11EdgeS005G017082E2AtanP6) / (13 : Rat)) = N3.frac (23533245186160843220439462434767111457341363777095079094701920237617617853046086038550371468626503424303720960104655643072302522782100969) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-30723732816640012007433927695482225224840720267061842745864452948918545935300317414383900491424532734964033204329920669263224778755733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23533245186160843220439462434767111457341363777095079094701920237617617853046086038550371468626503424303720960104655643072302522782100969 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-482855280400706276569198524209127198587699666948523355234513733188115661903217181519307563713265499966566501489130373002693705613702778763644834729194065464169 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanH0) - (((-q11EdgeS005G017082E2AtanDown) * q11EdgeS005G017082E2AtanP6) / (13 : Rat))) = N3.frac (-482855280400706276569198524209127198587699666948523355234513733188115661903217181519307563713265499966566501489130373002693705613702778763644834729194065464169) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-30723732816640012007433927695482225224840720267061842745864452948918545935300317414383900491424532734964033204329920669263224778755733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23533245186160843220439462434767111457341363777095079094701920237617617853046086038550371468626503424303720960104655643072302522782100969 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-482855280400706276551077925415783349307961280873752679412360883079752451000296702936341997966420013716882715458287965365979840474422193918479161786651847718039 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanH0) + (((-q11EdgeS005G017082E2AtanDown) * q11EdgeS005G017082E2AtanP6) / (13 : Rat))) = N3.frac (-482855280400706276551077925415783349307961280873752679412360883079752451000296702936341997966420013716882715458287965365979840474422193918479161786651847718039) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-3864020161 : Int) * 1099511627776 - (-30912161289 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G017082E2AtanUp - q11EdgeS005G017082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-482855280400706276551077925415783349307961280873752679412360883079752451000296702936341997966420013716882715458287965365979840474422193918479161786651847718039 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-482855280385081925056746384297718455172846483513480945708322702469702370417371717383549071037717881671049938142633031575717200326830476800204323918693865387159 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanH0) + (((-q11EdgeS005G017082E2AtanDown) * q11EdgeS005G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G017082E2AtanUp - q11EdgeS005G017082E2AtanDown)) = N3.frac (-482855280385081925056746384297718455172846483513480945708322702469702370417371717383549071037717881671049938142633031575717200326830476800204323918693865387159) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G017082E2AtanSeries.lo = N3.frac (-482855280400706276569198524209127198587699666948523355234513733188115661903217181519307563713265499966566501489130373002693705613702778763644834729194065464169) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9661a15ba8244a6c
  have hBridge53 : q11EdgeS005G017082E2AtanSeries.hi = N3.frac (-482855280385081925056746384297718455172846483513480945708322702469702370417371717383549071037717881671049938142633031575717200326830476800204323918693865387159) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08f184fcace5f126
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-482855280400706276569198524209127198587699666948523355234513733188115661903217181519307563713265499966566501489130373002693705613702778763644834729194065464169 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-482855280400706276569198524209127198587699666948523355234513733188115661903217181519307563713265499966566501489130373002693705613702778763644834729194065464169 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanH0) - (((-q11EdgeS005G017082E2AtanDown) * q11EdgeS005G017082E2AtanP6) / (13 : Rat))) = q11EdgeS005G017082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-482855280385081925056746384297718455172846483513480945708322702469702370417371717383549071037717881671049938142633031575717200326830476800204323918693865387159 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-482855280385081925056746384297718455172846483513480945708322702469702370417371717383549071037717881671049938142633031575717200326830476800204323918693865387159 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G017082E2AtanDown * q11EdgeS005G017082E2AtanH0) + (((-q11EdgeS005G017082E2AtanDown) * q11EdgeS005G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G017082E2AtanUp - q11EdgeS005G017082E2AtanDown)) = q11EdgeS005G017082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6024d2969d6ea13c : q11EdgeS005G017082E2AtanShifted.lo = N3.frac (1008219790144263424776529316412507765072485816435807261956581814740306943183470587342662605475751021113352362033171747058861324320421710388847321780720582537307471276790418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2b80e7d8f9b0658 : q11EdgeS005G017082E2AtanShifted.hi = N3.frac (1008219790145753479052960523693228055659586359475581545942903053501924786169849744308144393585721137973356145149250374783585825864051307367099580900276007320837798740493432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanShifted_exact : atanS q11EdgeS005G017082E2AtanReduced = q11EdgeS005G017082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082E2AtanReduced q11EdgeS005G017082E2AtanRatio q11EdgeS005G017082E2AtanIndex q11EdgeS005G017082E2AtanSeries q11EdgeS005G017082E2AtanShifted
    q11EdgeS005G017082E2AtanIndex_exact q11EdgeS005G017082E2AtanRatio_exact q11EdgeS005G017082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082E2AtanSeries.lo = N3.frac (-482855280400706276569198524209127198587699666948523355234513733188115661903217181519307563713265499966566501489130373002693705613702778763644834729194065464169) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9661a15ba8244a6c
  have hBridge9 : q11EdgeS005G017082E2AtanSeries.hi = N3.frac (-482855280385081925056746384297718455172846483513480945708322702469702370417371717383549071037717881671049938142633031575717200326830476800204323918693865387159) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08f184fcace5f126
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-482855280400706276569198524209127198587699666948523355234513733188115661903217181519307563713265499966566501489130373002693705613702778763644834729194065464169 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1008219790144263424776529316412507765072485816435807261956581814740306943183470587342662605475751021113352362033171747058861324320421710388847321780720582537307471276790418151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G017082E2AtanSeries.lo) = N3.frac (1008219790144263424776529316412507765072485816435807261956581814740306943183470587342662605475751021113352362033171747058861324320421710388847321780720582537307471276790418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-482855280385081925056746384297718455172846483513480945708322702469702370417371717383549071037717881671049938142633031575717200326830476800204323918693865387159 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1008219790145753479052960523693228055659586359475581545942903053501924786169849744308144393585721137973356145149250374783585825864051307367099580900276007320837798740493432089 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G017082E2AtanSeries.hi) = N3.frac (1008219790145753479052960523693228055659586359475581545942903053501924786169849744308144393585721137973356145149250374783585825864051307367099580900276007320837798740493432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082E2AtanShifted.lo = N3.frac (1008219790144263424776529316412507765072485816435807261956581814740306943183470587342662605475751021113352362033171747058861324320421710388847321780720582537307471276790418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6024d2969d6ea13c
  have hBridge21 : q11EdgeS005G017082E2AtanShifted.hi = N3.frac (1008219790145753479052960523693228055659586359475581545942903053501924786169849744308144393585721137973356145149250374783585825864051307367099580900276007320837798740493432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2b80e7d8f9b0658
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1008219790144263424776529316412507765072485816435807261956581814740306943183470587342662605475751021113352362033171747058861324320421710388847321780720582537307471276790418151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1008219790144263424776529316412507765072485816435807261956581814740306943183470587342662605475751021113352362033171747058861324320421710388847321780720582537307471276790418151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G017082E2AtanSeries.lo) = q11EdgeS005G017082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1008219790145753479052960523693228055659586359475581545942903053501924786169849744308144393585721137973356145149250374783585825864051307367099580900276007320837798740493432089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1008219790145753479052960523693228055659586359475581545942903053501924786169849744308144393585721137973356145149250374783585825864051307367099580900276007320837798740493432089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G017082E2AtanSeries.hi) = q11EdgeS005G017082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9d368562b426aef3 : q11EdgeS005G017082E2AtanPositive.lo = N3.frac (1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24ff76dcb29ac50d : q11EdgeS005G017082E2AtanPositive.hi = N3.frac (1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E2AtanPositive_exact : atanP q11EdgeS005G017082E2AtanMagnitude = q11EdgeS005G017082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082E2AtanMagnitude q11EdgeS005G017082E2AtanReduced q11EdgeS005G017082E2AtanShifted q11EdgeS005G017082E2AtanPositive
    q11EdgeS005G017082E2AtanReduced_exact q11EdgeS005G017082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E2AtanMagnitude = N3.frac (6570984475290925854319) (4645543595675000000000) := by simp only [q11EdgeS005G017082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4645543595675000000000 < (6570984475290925854319 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G017082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G017082E2AtanShifted.lo = N3.frac (1008219790144263424776529316412507765072485816435807261956581814740306943183470587342662605475751021113352362033171747058861324320421710388847321780720582537307471276790418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6024d2969d6ea13c
  have hBridge24 : q11EdgeS005G017082E2AtanShifted.hi = N3.frac (1008219790145753479052960523693228055659586359475581545942903053501924786169849744308144393585721137973356145149250374783585825864051307367099580900276007320837798740493432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2b80e7d8f9b0658
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1008219790145753479052960523693228055659586359475581545942903053501924786169849744308144393585721137973356145149250374783585825864051307367099580900276007320837798740493432089 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082E2AtanShifted.hi) = N3.frac (1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1008219790144263424776529316412507765072485816435807261956581814740306943183470587342662605475751021113352362033171747058861324320421710388847321780720582537307471276790418151 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082E2AtanShifted.lo) = N3.frac (1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G017082E2AtanPositive.lo = N3.frac (1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d368562b426aef3
  have hBridge46 : q11EdgeS005G017082E2AtanPositive.hi = N3.frac (1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24ff76dcb29ac50d
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082E2AtanShifted.hi) = q11EdgeS005G017082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082E2AtanShifted.lo) = q11EdgeS005G017082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G017082E2AtanValue_exact : atanI q11EdgeS005G017082E2AtanArgument = q11EdgeS005G017082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082E2AtanArgument q11EdgeS005G017082E2AtanMagnitude q11EdgeS005G017082E2AtanPositive q11EdgeS005G017082E2AtanValue
    q11EdgeS005G017082E2AtanMagnitude_exact q11EdgeS005G017082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E2AtanArgument = N3.frac (-6570984475290925854319) (4645543595675000000000) := by simp only [q11EdgeS005G017082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-6570984475290925854319 : Int) * 1 < (0 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082E2AtanPositive.lo = N3.frac (1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d368562b426aef3
  have hBridge10 : q11EdgeS005G017082E2AtanPositive.hi = N3.frac (1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24ff76dcb29ac50d
  have hBridge11 : (-q11EdgeS005G017082E2AtanPositive.hi) = N3.frac (-1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1050475895172 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1341925731722435210916755646283800600282472905174736827592956411795883866872508556153486671263696315635471435223185022960462637480812624212828085917905035913598569328983146496 rfl
  have hInt14 : (-1565266096351347345228658857791018825171603614550717866909371701610206621361622644040287519094183604903207113150413060806656460213244408178531441290298267230306807778184885529 : Int) * 1099511627776 < ((-1050475895172 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 296406267529583795024845796978412775401956438869817099543430917936231098228031058565590009945418715018547350182658792579650599420403015010362842140577652086401430671016853503 rfl
  have hBridge15 : (rdn (-q11EdgeS005G017082E2AtanPositive.hi)) = N3.frac (-1050475895172) 1099511627776 := root129_rdn_cert (-1050475895172 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G017082E2AtanPositive.lo) = N3.frac (-1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1050475895170 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1341925744430708210960262646582934102821149340012271880124187154731213429576357266815094389893002222039119673447642803895061089385252229724462443027380180784109038974558797823 rfl
  have hInt19 : (-1565266096349857290944035990514038439554795064294632516044628316128366008739561550426145156158710789969607946628288857928661864742585592122578615986236764250660525674189458151 : Int) * 1099511627776 ≤ (-1050475895170 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 296406254821310794981338796679279272863280004032282047012200175000901535524182347903982291316112808614899111958201011645052147515963409498728485031102507215890961025441202176 rfl
  have hBridge20 : (rup (-q11EdgeS005G017082E2AtanPositive.lo)) = N3.frac (-1050475895170) 1099511627776 := root129_rup_cert (-1050475895170 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G017082E2AtanValue.lo = N3.frac (-262618973793) (274877906944) := by simp only [q11EdgeS005G017082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G017082E2AtanValue.hi = N3.frac (-525237947585) (549755813888) := by simp only [q11EdgeS005G017082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1050475895172 : Int) * 274877906944 = (-262618973793 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G017082E2AtanPositive.hi)) = q11EdgeS005G017082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1050475895170 : Int) * 549755813888 = (-525237947585 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G017082E2AtanPositive.lo)) = q11EdgeS005G017082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G017082E2 : EV := ⟨⟨((-196727272343 : Rat) / 549755813888), ((-196727272339 : Rat) / 549755813888)⟩, ⟨((1257652971393 : Rat) / 2199023255552), ((157206621425 : Rat) / 274877906944)⟩, ⟨((-262618973793 : Rat) / 274877906944), ((-525237947585 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G017082E2AtU_exact : edge q11EdgeS005G017082E2U q11EdgeS005G017082Y = q11EdgeS005G017082E2 := by
  refine q11Edge082_exact q11EdgeS005G017082E2U q11EdgeS005G017082Y q11EdgeS005G017082E2LogArgument q11EdgeS005G017082E2AtanArgument q11EdgeS005G017082E2LogValue q11EdgeS005G017082E2AtanValue q11EdgeS005G017082E2
    q11EdgeS005G017082E2LogArgument_exact q11EdgeS005G017082E2AtanArgument_exact q11EdgeS005G017082E2LogValue_exact q11EdgeS005G017082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E2U = N3.frac (-6570984475290925854319) (4542244663422437845000) := by simp only [q11EdgeS005G017082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (4542244663422437845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-6570984475290925854319 : Int) * 1 < (0 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G017082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082E2LogValue.lo = N3.frac (1257652971393) (1099511627776) := by simp only [q11EdgeS005G017082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082E2LogValue.hi = N3.frac (157206621425) (137438953472) := by simp only [q11EdgeS005G017082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1257652971393 : Int) * (2199023255552 : Int) = (1257652971393 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.lo) = N3.frac (1257652971393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (157206621425 : Int) * (274877906944 : Int) = (157206621425 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.hi) = N3.frac (157206621425) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082E2AtanValue.lo = N3.frac (-262618973793) (274877906944) := by simp only [q11EdgeS005G017082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082E2AtanValue.hi = N3.frac (-525237947585) (549755813888) := by simp only [q11EdgeS005G017082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((157206621425 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-117671285519 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.hi) - (1 : Rat)) = N3.frac (-117671285519) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-6570984475290925854319 : Int) * (-117671285519 : Int) * (1248562705909113470519533895680000 : Int) = (773216190332874936793430048306561 : Int) * 4542244663422437845000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.hi) - (1 : Rat))) = N3.frac (773216190332874936793430048306561) (1248562705909113470519533895680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (-262618973793 : Int) * (3901758455965979595373543424 : Int) = (-3812524661896286916078984375 : Int) * 908448932684487569 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082E2AtanValue.lo) = N3.frac (-3812524661896286916078984375) (3901758455965979595373543424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((773216190332874936793430048306561 : Int) * 3901758455965979595373543424 + (-3812524661896286916078984375 : Int) * 1248562705909113470519533895680000) * (1248562705909113470519533895680000 : Int) = (-446791701473936876351844951693439 : Int) * 1248562705909113470519533895680000 * 3901758455965979595373543424 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E2AtanValue.lo)) = N3.frac (-446791701473936876351844951693439) (1248562705909113470519533895680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1257652971393 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-941370284159 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.lo) - (1 : Rat)) = N3.frac (-941370284159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-6570984475290925854319 : Int) * (-941370284159 : Int) * (9988501647272907764156271165440000 : Int) = (6185729522708996385674476867432721 : Int) * 4542244663422437845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.lo) - (1 : Rat))) = N3.frac (6185729522708996385674476867432721) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (-525237947585 : Int) * (7803516911931959190747086848 : Int) = (-7625049323778056508421484375 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082E2AtanValue.hi) = N3.frac (-7625049323778056508421484375) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((6185729522708996385674476867432721 : Int) * 7803516911931959190747086848 + (-7625049323778056508421484375 : Int) * 9988501647272907764156271165440000) * (9988501647272907764156271165440000 : Int) = (-3574333611726915945105023132567279 : Int) * 9988501647272907764156271165440000 * 7803516911931959190747086848 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E2AtanValue.hi)) = N3.frac (-3574333611726915945105023132567279) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1248562705909113470519533895680000 : Nat) := by decide +kernel
  have hInt79 : (-393454544686 : Int) * 1248562705909113470519533895680000 ≤ (-446791701473936876351844951693439 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-446791701473936876351844951693439 : Int) * 1099511627776 < ((-393454544686 : Int)+1) * 1248562705909113470519533895680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E2AtanValue.lo))) = N3.frac (-393454544686) 1099511627776 := root129_rdn_cert (-393454544686 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9988501647272907764156271165440000 : Nat) := by decide +kernel
  have hInt83 : ((-393454544678 : Int)-1) * 9988501647272907764156271165440000 < (-3574333611726915945105023132567279 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-3574333611726915945105023132567279 : Int) * 1099511627776 ≤ (-393454544678 : Int) * 9988501647272907764156271165440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E2AtanValue.hi))) = N3.frac (-393454544678) 1099511627776 := root129_rup_cert (-393454544678 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082E2.g.lo = N3.frac (-196727272343) (549755813888) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-393454544686 : Int) * 549755813888 = (-196727272343 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E2AtanValue.lo))) = q11EdgeS005G017082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082E2.g.hi = N3.frac (-196727272339) (549755813888) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-393454544678 : Int) * 549755813888 = (-196727272339 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E2AtanValue.hi))) = q11EdgeS005G017082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082E2.l.lo = N3.frac (1257652971393) (2199023255552) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1257652971393 : Int) * 2199023255552 = (1257652971393 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.lo) = q11EdgeS005G017082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082E2.l.hi = N3.frac (157206621425) (274877906944) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (157206621425 : Int) * 274877906944 = (157206621425 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E2LogValue.hi) = q11EdgeS005G017082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082E2.a.lo = N3.frac (-262618973793) (274877906944) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-262618973793 : Int) * 274877906944 = (-262618973793 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082E2AtanValue.lo = q11EdgeS005G017082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082E2.a.hi = N3.frac (-525237947585) (549755813888) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-525237947585 : Int) * 549755813888 = (-525237947585 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082E2AtanValue.hi = q11EdgeS005G017082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082E2_exact : edge (q11EdgeS005G017082X - 2) q11EdgeS005G017082Y = q11EdgeS005G017082E2 := by
  rw [q11EdgeS005G017082E2U_exact]
  exact q11EdgeS005G017082E2AtU_exact

end Li2Lean.P0.Q11Data
end
