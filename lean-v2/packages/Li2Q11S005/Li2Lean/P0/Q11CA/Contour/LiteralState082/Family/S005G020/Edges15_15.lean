/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G020.Coordinates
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

def q11EdgeS005G020082E2U : Rat := ((-37906333389942149717399 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082E2LogArgument : Rat := ((1923916001987022001337567401960417015563325201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082E2AtanArgument : Rat := ((-37906333389942149717399 : Rat) / 22068663097650000000000)
theorem q11EdgeS005G020082E2U_exact : q11EdgeS005G020082X - 2 = q11EdgeS005G020082E2U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 1 - (2 : Int) * 23574241182188703245000) * (23574241182188703245000 : Int) = (-37906333389942149717399 : Int) * 23574241182188703245000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X - (2 : Rat)) = N3.frac (-37906333389942149717399) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082E2U = N3.frac (-37906333389942149717399) (23574241182188703245000) := by simp only [q11EdgeS005G020082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-37906333389942149717399 : Int) * 23574241182188703245000 = (-37906333389942149717399 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X - (2 : Rat)) = q11EdgeS005G020082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082E2LogArgument_exact : q11EdgeS005G020082E2U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082E2LogArgument := by
  have hBridge1 : q11EdgeS005G020082E2U = N3.frac (-37906333389942149717399) (23574241182188703245000) := by simp only [q11EdgeS005G020082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37906333389942149717399 : Int) * (-37906333389942149717399 : Int) * (555744847316001828742947680094673530025000000 : Int) = (1436890111069443107902044901960417015563325201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E2U * q11EdgeS005G020082E2U) = N3.frac (1436890111069443107902044901960417015563325201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2U ^ 2) = (q11EdgeS005G020082E2U * q11EdgeS005G020082E2U) := pow_two q11EdgeS005G020082E2U
  have hBridge8 : (q11EdgeS005G020082E2U ^ 2) = N3.frac (1436890111069443107902044901960417015563325201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4413732619530000000 : Int) * (4413732619530000000 : Int) * (22229793892640073149717907203786941201 : Int) = (19481035636703155737420900000000000000 : Int) * 4714848236437740649 * 4714848236437740649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G020082Y * q11EdgeS005G020082Y) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G020082Y ^ 2) = (q11EdgeS005G020082Y * q11EdgeS005G020082Y) := pow_two q11EdgeS005G020082Y
  have hBridge16 : (q11EdgeS005G020082Y ^ 2) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := hBridge15.trans hBridge14
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1436890111069443107902044901960417015563325201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (1923916001987022001337567401960417015563325201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082E2U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (1923916001987022001337567401960417015563325201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082E2LogArgument = N3.frac (1923916001987022001337567401960417015563325201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1923916001987022001337567401960417015563325201 : Int) * 555744847316001828742947680094673530025000000 = (1923916001987022001337567401960417015563325201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082E2U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082E2AtanArgument_exact : q11EdgeS005G020082E2U / q11EdgeS005G020082Y = q11EdgeS005G020082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G020082E2U = N3.frac (-37906333389942149717399) (23574241182188703245000) := by simp only [q11EdgeS005G020082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37906333389942149717399 : Int) * 4714848236437740649 * (22068663097650000000000 : Int) = (-37906333389942149717399 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E2U / q11EdgeS005G020082Y) = N3.frac (-37906333389942149717399) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082E2AtanArgument = N3.frac (-37906333389942149717399) (22068663097650000000000) := by simp only [q11EdgeS005G020082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-37906333389942149717399 : Int) * 22068663097650000000000 = (-37906333389942149717399 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082E2U / q11EdgeS005G020082Y) = q11EdgeS005G020082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082E2LogK : Int := 2
def q11EdgeS005G020082E2LogDown : Rat := ((951591375639 : Rat) / 1099511627776)
def q11EdgeS005G020082E2LogUp : Rat := ((118948921955 : Rat) / 137438953472)
def q11EdgeS005G020082E2LogY : Rat := ((-147920252137 : Rat) / 2051103003415)
theorem q11EdgeS005G020082E2LogK_exact : logRed q11EdgeS005G020082E2LogArgument = q11EdgeS005G020082E2LogK := by
  have hBridge1 : q11EdgeS005G020082E2LogArgument = N3.frac (1923916001987022001337567401960417015563325201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-247078932365434683234552615086942368741285199 : Int) * 1923916001987022001337567401960417015563325201 + (855354960153926856066757158077014174930800669 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082E2LogArgument.num = (1923916001987022001337567401960417015563325201 : Int) ∧ q11EdgeS005G020082E2LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (-247078932365434683234552615086942368741285199) (855354960153926856066757158077014174930800669) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1923916001987022001337567401960417015563325201 := by decide +kernel
  have hInt6 : (1923916001987022001337567401960417015563325201 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1923916001987022001337567401960417015563325201 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 555744847316001828742947680094673530025000000 := by decide +kernel
  have hInt9 : (555744847316001828742947680094673530025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 555744847316001828742947680094673530025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2222979389264007314971790720378694120100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1923916001987022001337567401960417015563325201 : Int) * 1 * (2222979389264007314971790720378694120100000000 : Int) = (1923916001987022001337567401960417015563325201 : Int) * 555744847316001828742947680094673530025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082E2LogArgument / pow2z (2 : Int)) = N3.frac (1923916001987022001337567401960417015563325201) (2222979389264007314971790720378694120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2222979389264007314971790720378694120100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1923916001987022001337567401960417015563325201 : Int) * 3 ≤ (4 : Int) * 2222979389264007314971790720378694120100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2222979389264007314971790720378694120100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2222979389264007314971790720378694120100000000 ≤ (1923916001987022001337567401960417015563325201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 148 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1923916001987022001337567401960417015563325201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G020082E2LogDown_exact : rdn (q11EdgeS005G020082E2LogArgument / pow2z q11EdgeS005G020082E2LogK) = q11EdgeS005G020082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G020082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G020082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E2LogArgument = N3.frac (1923916001987022001337567401960417015563325201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2222979389264007314971790720378694120100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1923916001987022001337567401960417015563325201 : Int) * 1 * (2222979389264007314971790720378694120100000000 : Int) = (1923916001987022001337567401960417015563325201 : Int) * 555744847316001828742947680094673530025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E2LogArgument / pow2z q11EdgeS005G020082E2LogK) = N3.frac (1923916001987022001337567401960417015563325201) (2222979389264007314971790720378694120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2222979389264007314971790720378694120100000000 : Nat) := by decide +kernel
  have hInt17 : (951591375639 : Int) * 2222979389264007314971790720378694120100000000 ≤ (1923916001987022001337567401960417015563325201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1923916001987022001337567401960417015563325201 : Int) * 1099511627776 < ((951591375639 : Int)+1) * 2222979389264007314971790720378694120100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082E2LogArgument / pow2z q11EdgeS005G020082E2LogK)) = N3.frac (951591375639) 1099511627776 := root129_rdn_cert (951591375639 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082E2LogDown = N3.frac (951591375639) (1099511627776) := by simp only [q11EdgeS005G020082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (951591375639 : Int) * 1099511627776 = (951591375639 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082E2LogArgument / pow2z q11EdgeS005G020082E2LogK)) = q11EdgeS005G020082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082E2LogUp_exact : rup (q11EdgeS005G020082E2LogArgument / pow2z q11EdgeS005G020082E2LogK) = q11EdgeS005G020082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G020082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G020082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E2LogArgument = N3.frac (1923916001987022001337567401960417015563325201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2222979389264007314971790720378694120100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1923916001987022001337567401960417015563325201 : Int) * 1 * (2222979389264007314971790720378694120100000000 : Int) = (1923916001987022001337567401960417015563325201 : Int) * 555744847316001828742947680094673530025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E2LogArgument / pow2z q11EdgeS005G020082E2LogK) = N3.frac (1923916001987022001337567401960417015563325201) (2222979389264007314971790720378694120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2222979389264007314971790720378694120100000000 : Nat) := by decide +kernel
  have hInt17 : ((951591375640 : Int)-1) * 2222979389264007314971790720378694120100000000 < (1923916001987022001337567401960417015563325201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1923916001987022001337567401960417015563325201 : Int) * 1099511627776 ≤ (951591375640 : Int) * 2222979389264007314971790720378694120100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082E2LogArgument / pow2z q11EdgeS005G020082E2LogK)) = N3.frac (951591375640) 1099511627776 := root129_rup_cert (951591375640 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082E2LogUp = N3.frac (118948921955) (137438953472) := by simp only [q11EdgeS005G020082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (951591375640 : Int) * 137438953472 = (118948921955 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082E2LogArgument / pow2z q11EdgeS005G020082E2LogK)) = q11EdgeS005G020082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082E2LogY_exact : logCoordinate q11EdgeS005G020082E2LogDown = q11EdgeS005G020082E2LogY := by
  have hBridge1 : q11EdgeS005G020082E2LogDown = N3.frac (951591375639) (1099511627776) := by simp only [q11EdgeS005G020082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((951591375639 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-147920252137 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082E2LogDown - (1 : Rat)) = N3.frac (-147920252137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((951591375639 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2051103003415 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082E2LogDown + (1 : Rat)) = N3.frac (2051103003415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-147920252137 : Int) * 1099511627776 * (2051103003415 : Int) = (-147920252137 : Int) * 1099511627776 * (2051103003415 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082E2LogDown - (1 : Rat)) / (q11EdgeS005G020082E2LogDown + (1 : Rat))) = N3.frac (-147920252137) (2051103003415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082E2LogDown = ((q11EdgeS005G020082E2LogDown - (1 : Rat)) / (q11EdgeS005G020082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082E2LogDown = N3.frac (-147920252137) (2051103003415) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-147920252137 : Int) * 2051103003415 = (-147920252137 : Int) * 2051103003415 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082E2LogDown = q11EdgeS005G020082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082E2LogH0 : Rat := ((130696667170049698546610480676592041753991880942356491660798500298455708159310010622932770641351057078709438939768063062310116 : Rat) / 130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875)
def q11EdgeS005G020082E2LogH1 : Rat := ((10369835629347733057939095137010282119045946216673291571351447691684121058989606927622042709198268289 : Rat) / 31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875)
def q11EdgeS005G020082E2LogH2 : Rat := ((1479813325679077828978850767810530168622230912658056192817781123542729799456 : Rat) / 7371570407310894430643781976112205601398662570075163909525007708655136421875)
def q11EdgeS005G020082E2LogH3 : Rat := ((1759323767964112986312752674545866691524165423150543 : Rat) / 12265439562111459940540988744955362429983728421783125)
def q11EdgeS005G020082E2LogH4 : Rat := ((46474182445728831395885396 : Rat) / 416495329531185316664560275)
def q11EdgeS005G020082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082E2LogP1 : Rat := ((21880400992273653066769 : Rat) / 4207023530618033501662225)
def q11EdgeS005G020082E2LogP2 : Rat := ((478751947582689861731267425670648078772099361 : Rat) / 17699046987173823868024514783485371471837991950625)
def q11EdgeS005G020082E2LogP3 : Rat := ((10475284588941231191330801234942300390819981603650688989970035234609 : Rat) / 74460307144554489198422040162749551529279419899749130399242502107627640625)
def q11EdgeS005G020082E2LogP4 : Rat := ((229203427314218620941537616599404647698371446158651801418067010685938839555493739256608321 : Rat) / 313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625)
def q11EdgeS005G020082E2LogP5 : Rat := ((5015062898438551230152593146866506815149659110096490828658677057315571206019509509230411955873404545291093984849 : Rat) / 1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625)
def q11EdgeS005G020082E2LogP6 : Rat := ((109731587219309658929470758927698892068253313833633038348285043641062794164712698684262769606307161383970562410599184396984937671382881 : Rat) / 5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625)
theorem q11EdgeS005G020082E2LogH6_exact : hsum (q11EdgeS005G020082E2LogY ^ 2) 6 0 = q11EdgeS005G020082E2LogH6 := by
  have hBridge1 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge8 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082E2LogH5_exact : hsum (q11EdgeS005G020082E2LogY ^ 2) 5 1 = q11EdgeS005G020082E2LogH5 := by
  have hBridge1 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge8 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21880400992273653066769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4207023530618033501662225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH6)) = q11EdgeS005G020082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 5 0 q11EdgeS005G020082E2LogH6 q11EdgeS005G020082E2LogH5 q11EdgeS005G020082E2LogH6_exact hBridge32
theorem q11EdgeS005G020082E2LogH4_exact : hsum (q11EdgeS005G020082E2LogY ^ 2) 4 2 = q11EdgeS005G020082E2LogH4 := by
  have hBridge1 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge8 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E2LogH4 = N3.frac (46474182445728831395885396) (416495329531185316664560275) := by simp only [q11EdgeS005G020082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46277258836798368518284475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21880400992273653066769 : Int) * (1 : Int) * (46277258836798368518284475 : Int) = (21880400992273653066769 : Int) * 4207023530618033501662225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH5) = N3.frac (21880400992273653066769) (46277258836798368518284475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46277258836798368518284475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (416495329531185316664560275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46277258836798368518284475 + (21880400992273653066769 : Int) * 9) * (416495329531185316664560275 : Int) = (46474182445728831395885396 : Int) * 9 * 46277258836798368518284475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH5)) = N3.frac (46474182445728831395885396) (416495329531185316664560275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (416495329531185316664560275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (416495329531185316664560275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46474182445728831395885396 : Int) * 416495329531185316664560275 = (46474182445728831395885396 : Int) * 416495329531185316664560275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH5)) = q11EdgeS005G020082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 4 1 q11EdgeS005G020082E2LogH5 q11EdgeS005G020082E2LogH4 q11EdgeS005G020082E2LogH5_exact hBridge32
theorem q11EdgeS005G020082E2LogH3_exact : hsum (q11EdgeS005G020082E2LogY ^ 2) 3 3 = q11EdgeS005G020082E2LogH3 := by
  have hBridge1 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge8 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E2LogH3 = N3.frac (1759323767964112986312752674545866691524165423150543) (12265439562111459940540988744955362429983728421783125) := by simp only [q11EdgeS005G020082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E2LogH4 = N3.frac (46474182445728831395885396) (416495329531185316664560275) := by simp only [q11EdgeS005G020082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (416495329531185316664560275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1752205651730208562934426963565051775711961203111875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21880400992273653066769 : Int) * (46474182445728831395885396 : Int) * (1752205651730208562934426963565051775711961203111875 : Int) = (1016873747700631911189387282973559401743460005524 : Int) * 4207023530618033501662225 * 416495329531185316664560275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH4) = N3.frac (1016873747700631911189387282973559401743460005524) (1752205651730208562934426963565051775711961203111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1752205651730208562934426963565051775711961203111875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12265439562111459940540988744955362429983728421783125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1752205651730208562934426963565051775711961203111875 + (1016873747700631911189387282973559401743460005524 : Int) * 7) * (12265439562111459940540988744955362429983728421783125 : Int) = (1759323767964112986312752674545866691524165423150543 : Int) * 7 * 1752205651730208562934426963565051775711961203111875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH4)) = N3.frac (1759323767964112986312752674545866691524165423150543) (12265439562111459940540988744955362429983728421783125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12265439562111459940540988744955362429983728421783125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12265439562111459940540988744955362429983728421783125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1759323767964112986312752674545866691524165423150543 : Int) * 12265439562111459940540988744955362429983728421783125 = (1759323767964112986312752674545866691524165423150543 : Int) * 12265439562111459940540988744955362429983728421783125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH4)) = q11EdgeS005G020082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 3 2 q11EdgeS005G020082E2LogH4 q11EdgeS005G020082E2LogH3 q11EdgeS005G020082E2LogH4_exact hBridge32
theorem q11EdgeS005G020082E2LogH2_exact : hsum (q11EdgeS005G020082E2LogY ^ 2) 2 4 = q11EdgeS005G020082E2LogH2 := by
  have hBridge1 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge8 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E2LogH2 = N3.frac (1479813325679077828978850767810530168622230912658056192817781123542729799456) (7371570407310894430643781976112205601398662570075163909525007708655136421875) := by simp only [q11EdgeS005G020082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E2LogH3 = N3.frac (1759323767964112986312752674545866691524165423150543) (12265439562111459940540988744955362429983728421783125) := by simp only [q11EdgeS005G020082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12265439562111459940540988744955362429983728421783125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7371570407310894430643781976112205601398662570075163909525007708655136421875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21880400992273653066769 : Int) * (1759323767964112986312752674545866691524165423150543 : Int) * (7371570407310894430643781976112205601398662570075163909525007708655136421875 : Int) = (5499244216898942850094372588089048342498398643023410912779581811702515081 : Int) * 4207023530618033501662225 * 12265439562111459940540988744955362429983728421783125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH3) = N3.frac (5499244216898942850094372588089048342498398643023410912779581811702515081) (7371570407310894430643781976112205601398662570075163909525007708655136421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7371570407310894430643781976112205601398662570075163909525007708655136421875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7371570407310894430643781976112205601398662570075163909525007708655136421875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7371570407310894430643781976112205601398662570075163909525007708655136421875 + (5499244216898942850094372588089048342498398643023410912779581811702515081 : Int) * 5) * (7371570407310894430643781976112205601398662570075163909525007708655136421875 : Int) = (1479813325679077828978850767810530168622230912658056192817781123542729799456 : Int) * 5 * 7371570407310894430643781976112205601398662570075163909525007708655136421875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH3)) = N3.frac (1479813325679077828978850767810530168622230912658056192817781123542729799456) (7371570407310894430643781976112205601398662570075163909525007708655136421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7371570407310894430643781976112205601398662570075163909525007708655136421875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7371570407310894430643781976112205601398662570075163909525007708655136421875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1479813325679077828978850767810530168622230912658056192817781123542729799456 : Int) * 7371570407310894430643781976112205601398662570075163909525007708655136421875 = (1479813325679077828978850767810530168622230912658056192817781123542729799456 : Int) * 7371570407310894430643781976112205601398662570075163909525007708655136421875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH3)) = q11EdgeS005G020082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 2 3 q11EdgeS005G020082E2LogH3 q11EdgeS005G020082E2LogH2 q11EdgeS005G020082E2LogH3_exact hBridge32
theorem q11EdgeS005G020082E2LogH1_exact : hsum (q11EdgeS005G020082E2LogY ^ 2) 1 5 = q11EdgeS005G020082E2LogH1 := by
  have hBridge1 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge8 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E2LogH1 = N3.frac (10369835629347733057939095137010282119045946216673291571351447691684121058989606927622042709198268289) (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875) := by simp only [q11EdgeS005G020082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E2LogH2 = N3.frac (1479813325679077828978850767810530168622230912658056192817781123542729799456) (7371570407310894430643781976112205601398662570075163909525007708655136421875) := by simp only [q11EdgeS005G020082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7371570407310894430643781976112205601398662570075163909525007708655136421875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21880400992273653066769 : Int) * (1479813325679077828978850767810530168622230912658056192817781123542729799456 : Int) * (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 : Int) = (32378908959568269057651765314421382981820330462751666262801272229402137854456289935987058747877664 : Int) * 4207023530618033501662225 * 7371570407310894430643781976112205601398662570075163909525007708655136421875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH2) = N3.frac (32378908959568269057651765314421382981820330462751666262801272229402137854456289935987058747877664) (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 + (32378908959568269057651765314421382981820330462751666262801272229402137854456289935987058747877664 : Int) * 3) * (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 : Int) = (10369835629347733057939095137010282119045946216673291571351447691684121058989606927622042709198268289 : Int) * 3 * 31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH2)) = N3.frac (10369835629347733057939095137010282119045946216673291571351447691684121058989606927622042709198268289) (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10369835629347733057939095137010282119045946216673291571351447691684121058989606927622042709198268289 : Int) * 31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 = (10369835629347733057939095137010282119045946216673291571351447691684121058989606927622042709198268289 : Int) * 31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH2)) = q11EdgeS005G020082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 1 4 q11EdgeS005G020082E2LogH2 q11EdgeS005G020082E2LogH1 q11EdgeS005G020082E2LogH2_exact hBridge32
theorem q11EdgeS005G020082E2LogH0_exact : hsum (q11EdgeS005G020082E2LogY ^ 2) 0 6 = q11EdgeS005G020082E2LogH0 := by
  have hBridge1 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge8 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E2LogH0 = N3.frac (130696667170049698546610480676592041753991880942356491660798500298455708159310010622932770641351057078709438939768063062310116) (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875) := by simp only [q11EdgeS005G020082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E2LogH1 = N3.frac (10369835629347733057939095137010282119045946216673291571351447691684121058989606927622042709198268289) (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875) := by simp only [q11EdgeS005G020082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21880400992273653066769 : Int) * (10369835629347733057939095137010282119045946216673291571351447691684121058989606927622042709198268289 : Int) * (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 : Int) = (226896161794094820035743221041845148538836501628639742964313534053195395212501531643044177387649776799214146050548892388241 : Int) * 4207023530618033501662225 * 31012370161164494366644330115087582208192377658631619715265939258364156763405451913058166951351171875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH1) = N3.frac (226896161794094820035743221041845148538836501628639742964313534053195395212501531643044177387649776799214146050548892388241) (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 + (226896161794094820035743221041845148538836501628639742964313534053195395212501531643044177387649776799214146050548892388241 : Int) * 1) * (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 : Int) = (130696667170049698546610480676592041753991880942356491660798500298455708159310010622932770641351057078709438939768063062310116 : Int) * 1 * 130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH1)) = N3.frac (130696667170049698546610480676592041753991880942356491660798500298455708159310010622932770641351057078709438939768063062310116) (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (130696667170049698546610480676592041753991880942356491660798500298455708159310010622932770641351057078709438939768063062310116 : Int) * 130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 = (130696667170049698546610480676592041753991880942356491660798500298455708159310010622932770641351057078709438939768063062310116 : Int) * 130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082E2LogY ^ 2) * q11EdgeS005G020082E2LogH1)) = q11EdgeS005G020082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 0 5 q11EdgeS005G020082E2LogH1 q11EdgeS005G020082E2LogH0 q11EdgeS005G020082E2LogH1_exact hBridge32
theorem q11EdgeS005G020082E2LogP0_exact : (q11EdgeS005G020082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082E2LogP0 := by
  have hBridge1 : q11EdgeS005G020082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082E2LogP1_exact : (q11EdgeS005G020082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082E2LogP1 := by
  have hBridge1 : q11EdgeS005G020082E2LogP1 = N3.frac (21880400992273653066769) (4207023530618033501662225) := by simp only [q11EdgeS005G020082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge10 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (21880400992273653066769 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 1 * 4207023530618033501662225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E2LogP0 * (q11EdgeS005G020082E2LogY ^ 2)) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21880400992273653066769 : Int) * 4207023530618033501662225 = (21880400992273653066769 : Int) * 4207023530618033501662225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E2LogP0 * (q11EdgeS005G020082E2LogY ^ 2)) = q11EdgeS005G020082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 0 q11EdgeS005G020082E2LogP0 q11EdgeS005G020082E2LogP1 q11EdgeS005G020082E2LogP0_exact hBridge19
theorem q11EdgeS005G020082E2LogP2_exact : (q11EdgeS005G020082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082E2LogP2 := by
  have hBridge1 : q11EdgeS005G020082E2LogP2 = N3.frac (478751947582689861731267425670648078772099361) (17699046987173823868024514783485371471837991950625) := by simp only [q11EdgeS005G020082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E2LogP1 = N3.frac (21880400992273653066769) (4207023530618033501662225) := by simp only [q11EdgeS005G020082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge10 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge9.trans hBridge8
  have hInt11 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17699046987173823868024514783485371471837991950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21880400992273653066769 : Int) * (21880400992273653066769 : Int) * (17699046987173823868024514783485371471837991950625 : Int) = (478751947582689861731267425670648078772099361 : Int) * 4207023530618033501662225 * 4207023530618033501662225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E2LogP1 * (q11EdgeS005G020082E2LogY ^ 2)) = N3.frac (478751947582689861731267425670648078772099361) (17699046987173823868024514783485371471837991950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17699046987173823868024514783485371471837991950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17699046987173823868024514783485371471837991950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (478751947582689861731267425670648078772099361 : Int) * 17699046987173823868024514783485371471837991950625 = (478751947582689861731267425670648078772099361 : Int) * 17699046987173823868024514783485371471837991950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E2LogP1 * (q11EdgeS005G020082E2LogY ^ 2)) = q11EdgeS005G020082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 1 q11EdgeS005G020082E2LogP1 q11EdgeS005G020082E2LogP2 q11EdgeS005G020082E2LogP1_exact hBridge19
theorem q11EdgeS005G020082E2LogP3_exact : (q11EdgeS005G020082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082E2LogP3 := by
  have hBridge1 : q11EdgeS005G020082E2LogP3 = N3.frac (10475284588941231191330801234942300390819981603650688989970035234609) (74460307144554489198422040162749551529279419899749130399242502107627640625) := by simp only [q11EdgeS005G020082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E2LogP2 = N3.frac (478751947582689861731267425670648078772099361) (17699046987173823868024514783485371471837991950625) := by simp only [q11EdgeS005G020082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge10 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge9.trans hBridge8
  have hInt11 : (17699046987173823868024514783485371471837991950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (74460307144554489198422040162749551529279419899749130399242502107627640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (478751947582689861731267425670648078772099361 : Int) * (21880400992273653066769 : Int) * (74460307144554489198422040162749551529279419899749130399242502107627640625 : Int) = (10475284588941231191330801234942300390819981603650688989970035234609 : Int) * 17699046987173823868024514783485371471837991950625 * 4207023530618033501662225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E2LogP2 * (q11EdgeS005G020082E2LogY ^ 2)) = N3.frac (10475284588941231191330801234942300390819981603650688989970035234609) (74460307144554489198422040162749551529279419899749130399242502107627640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74460307144554489198422040162749551529279419899749130399242502107627640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (74460307144554489198422040162749551529279419899749130399242502107627640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10475284588941231191330801234942300390819981603650688989970035234609 : Int) * 74460307144554489198422040162749551529279419899749130399242502107627640625 = (10475284588941231191330801234942300390819981603650688989970035234609 : Int) * 74460307144554489198422040162749551529279419899749130399242502107627640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E2LogP2 * (q11EdgeS005G020082E2LogY ^ 2)) = q11EdgeS005G020082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 2 q11EdgeS005G020082E2LogP2 q11EdgeS005G020082E2LogP3 q11EdgeS005G020082E2LogP2_exact hBridge19
theorem q11EdgeS005G020082E2LogP4_exact : (q11EdgeS005G020082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082E2LogP4 := by
  have hBridge1 : q11EdgeS005G020082E2LogP4 = N3.frac (229203427314218620941537616599404647698371446158651801418067010685938839555493739256608321) (313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625) := by simp only [q11EdgeS005G020082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E2LogP3 = N3.frac (10475284588941231191330801234942300390819981603650688989970035234609) (74460307144554489198422040162749551529279419899749130399242502107627640625) := by simp only [q11EdgeS005G020082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge10 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge9.trans hBridge8
  have hInt11 : (74460307144554489198422040162749551529279419899749130399242502107627640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10475284588941231191330801234942300390819981603650688989970035234609 : Int) * (21880400992273653066769 : Int) * (313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625 : Int) = (229203427314218620941537616599404647698371446158651801418067010685938839555493739256608321 : Int) * 74460307144554489198422040162749551529279419899749130399242502107627640625 * 4207023530618033501662225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E2LogP3 * (q11EdgeS005G020082E2LogY ^ 2)) = N3.frac (229203427314218620941537616599404647698371446158651801418067010685938839555493739256608321) (313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (229203427314218620941537616599404647698371446158651801418067010685938839555493739256608321 : Int) * 313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625 = (229203427314218620941537616599404647698371446158651801418067010685938839555493739256608321 : Int) * 313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E2LogP3 * (q11EdgeS005G020082E2LogY ^ 2)) = q11EdgeS005G020082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 3 q11EdgeS005G020082E2LogP3 q11EdgeS005G020082E2LogP4 q11EdgeS005G020082E2LogP3_exact hBridge19
theorem q11EdgeS005G020082E2LogP5_exact : (q11EdgeS005G020082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082E2LogP5 := by
  have hBridge1 : q11EdgeS005G020082E2LogP5 = N3.frac (5015062898438551230152593146866506815149659110096490828658677057315571206019509509230411955873404545291093984849) (1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625) := by simp only [q11EdgeS005G020082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E2LogP4 = N3.frac (229203427314218620941537616599404647698371446158651801418067010685938839555493739256608321) (313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625) := by simp only [q11EdgeS005G020082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge10 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge9.trans hBridge8
  have hInt11 : (313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (229203427314218620941537616599404647698371446158651801418067010685938839555493739256608321 : Int) * (21880400992273653066769 : Int) * (1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625 : Int) = (5015062898438551230152593146866506815149659110096490828658677057315571206019509509230411955873404545291093984849 : Int) * 313256264254186811784286162778662446547397754127592118336019588468324815791974261748062292437890625 * 4207023530618033501662225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E2LogP4 * (q11EdgeS005G020082E2LogY ^ 2)) = N3.frac (5015062898438551230152593146866506815149659110096490828658677057315571206019509509230411955873404545291093984849) (1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5015062898438551230152593146866506815149659110096490828658677057315571206019509509230411955873404545291093984849 : Int) * 1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625 = (5015062898438551230152593146866506815149659110096490828658677057315571206019509509230411955873404545291093984849 : Int) * 1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E2LogP4 * (q11EdgeS005G020082E2LogY ^ 2)) = q11EdgeS005G020082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 4 q11EdgeS005G020082E2LogP4 q11EdgeS005G020082E2LogP5 q11EdgeS005G020082E2LogP4_exact hBridge19
theorem q11EdgeS005G020082E2LogP6_exact : (q11EdgeS005G020082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082E2LogP6 := by
  have hBridge1 : q11EdgeS005G020082E2LogP6 = N3.frac (109731587219309658929470758927698892068253313833633038348285043641062794164712698684262769606307161383970562410599184396984937671382881) (5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625) := by simp only [q11EdgeS005G020082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E2LogP5 = N3.frac (5015062898438551230152593146866506815149659110096490828658677057315571206019509509230411955873404545291093984849) (1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625) := by simp only [q11EdgeS005G020082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge10 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge9.trans hBridge8
  have hInt11 : (1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5015062898438551230152593146866506815149659110096490828658677057315571206019509509230411955873404545291093984849 : Int) * (21880400992273653066769 : Int) * (5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625 : Int) = (109731587219309658929470758927698892068253313833633038348285043641062794164712698684262769606307161383970562410599184396984937671382881 : Int) * 1317876474830864684106815529854042389954071155966947999170042290549520330950479889811007338019832396988992169633510244140625 * 4207023530618033501662225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E2LogP5 * (q11EdgeS005G020082E2LogY ^ 2)) = N3.frac (109731587219309658929470758927698892068253313833633038348285043641062794164712698684262769606307161383970562410599184396984937671382881) (5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (109731587219309658929470758927698892068253313833633038348285043641062794164712698684262769606307161383970562410599184396984937671382881 : Int) * 5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625 = (109731587219309658929470758927698892068253313833633038348285043641062794164712698684262769606307161383970562410599184396984937671382881 : Int) * 5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E2LogP5 * (q11EdgeS005G020082E2LogY ^ 2)) = q11EdgeS005G020082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2LogY ^ 2) 5 q11EdgeS005G020082E2LogP5 q11EdgeS005G020082E2LogP6 q11EdgeS005G020082E2LogP5_exact hBridge19
def q11EdgeS005G020082E2LogPositive : QI := ⟨((1365383095277 : Rat) / 1099511627776), ((1365383095279 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082E2LogPositive_exact : logPos q11EdgeS005G020082E2LogArgument q11EdgeS005G020082E2LogK = q11EdgeS005G020082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082E2LogArgument q11EdgeS005G020082E2LogK q11EdgeS005G020082E2LogDown q11EdgeS005G020082E2LogUp q11EdgeS005G020082E2LogY q11EdgeS005G020082E2LogH0 q11EdgeS005G020082E2LogP6 q11EdgeS005G020082E2LogPositive
    q11EdgeS005G020082E2LogDown_exact q11EdgeS005G020082E2LogUp_exact q11EdgeS005G020082E2LogY_exact q11EdgeS005G020082E2LogH0_exact q11EdgeS005G020082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E2LogDown = N3.frac (951591375639) (1099511627776) := by simp only [q11EdgeS005G020082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082E2LogUp = N3.frac (118948921955) (137438953472) := by simp only [q11EdgeS005G020082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082E2LogY = N3.frac (-147920252137) (2051103003415) := by simp only [q11EdgeS005G020082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082E2LogH0 = N3.frac (130696667170049698546610480676592041753991880942356491660798500298455708159310010622932770641351057078709438939768063062310116) (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875) := by simp only [q11EdgeS005G020082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082E2LogP6 = N3.frac (109731587219309658929470758927698892068253313833633038348285043641062794164712698684262769606307161383970562410599184396984937671382881) (5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625) := by simp only [q11EdgeS005G020082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (951591375639 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2051103003415 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-147920252137 : Int) * 1 < (0 : Int) * 2051103003415 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G020082E2LogY) = N3.frac (147920252137) (2051103003415) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-147920252137) (2051103003415))
  have hInt18 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-147920252137 : Int) * (130696667170049698546610480676592041753991880942356491660798500298455708159310010622932770641351057078709438939768063062310116 : Int) * (267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125 : Int) = (-19332683961259321663835464748408261170138110755244257409404052042899038102652024935292363867668639561414178862532297844477028700405717892 : Int) * 2051103003415 * 130469771008255603726574737455550196605453044440727851917834186764402512764097509091289726463963407301910224793717514169921875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogH0) = N3.frac (-19332683961259321663835464748408261170138110755244257409404052042899038102652024935292363867668639561414178862532297844477028700405717892) (267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-19332683961259321663835464748408261170138110755244257409404052042899038102652024935292363867668639561414178862532297844477028700405717892 : Int) * (267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125 : Int) = (-38665367922518643327670929496816522340276221510488514818808104085798076205304049870584727735337279122828357725064595688954057400811435784 : Int) * 1 * 267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogH0)) = N3.frac (-38665367922518643327670929496816522340276221510488514818808104085798076205304049870584727735337279122828357725064595688954057400811435784) (267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11372006970145853965028066314014527356067215367232777109280815757459553247900369608251949196775381640707380229333653969430760070998712887461601516673782958984375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (147920252137 : Int) * (109731587219309658929470758927698892068253313833633038348285043641062794164712698684262769606307161383970562410599184396984937671382881 : Int) * (11372006970145853965028066314014527356067215367232777109280815757459553247900369608251949196775381640707380229333653969430760070998712887461601516673782958984375 : Int) = (16231524048873491463926788160553963867951579595456789103211713676932057039494034697541857034126895537385675461961525877248568282942185406985466697 : Int) * 2051103003415 * 5544337340061392308781378399586037425463712723970565182207493070909147132418816681093874969145771139272172966798441271751873566547396526504150390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) = N3.frac (16231524048873491463926788160553963867951579595456789103211713676932057039494034697541857034126895537385675461961525877248568282942185406985466697) (11372006970145853965028066314014527356067215367232777109280815757459553247900369608251949196775381640707380229333653969430760070998712887461601516673782958984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2051103003415 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-147920252137 : Int) * (-147920252137 : Int) * (4207023530618033501662225 : Int) = (21880400992273653066769 : Int) * 2051103003415 * 2051103003415 := by decide +kernel
  have hBridge37 : (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) = N3.frac (21880400992273653066769) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G020082E2LogY ^ 2) = (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogY) := pow_two q11EdgeS005G020082E2LogY
  have hBridge39 : (q11EdgeS005G020082E2LogY ^ 2) = N3.frac (21880400992273653066769) (4207023530618033501662225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4207023530618033501662225 - (21880400992273653066769 : Int) * 1) * (4207023530618033501662225 : Int) = (4185143129625759848595456 : Int) * 1 * 4207023530618033501662225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2)) = N3.frac (4185143129625759848595456) (4207023530618033501662225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11372006970145853965028066314014527356067215367232777109280815757459553247900369608251949196775381640707380229333653969430760070998712887461601516673782958984375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4207023530618033501662225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (11312862049566536763136253626971056875536389061974412561828494779659084532374335287187221577338581229904728677376416137552266767265164917684276979302400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4185143129625759848595456 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (16231524048873491463926788160553963867951579595456789103211713676932057039494034697541857034126895537385675461961525877248568282942185406985466697 : Int) * 4207023530618033501662225 * (11312862049566536763136253626971056875536389061974412561828494779659084532374335287187221577338581229904728677376416137552266767265164917684276979302400000000000 : Int) = (16231524048873491463926788160553963867951579595456789103211713676932057039494034697541857034126895537385675461961525877248568282942185406985466697 : Int) * 11372006970145853965028066314014527356067215367232777109280815757459553247900369608251949196775381640707380229333653969430760070998712887461601516673782958984375 * (4185143129625759848595456 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) / ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2))) = N3.frac (16231524048873491463926788160553963867951579595456789103211713676932057039494034697541857034126895537385675461961525877248568282942185406985466697) (11312862049566536763136253626971056875536389061974412561828494779659084532374335287187221577338581229904728677376416137552266767265164917684276979302400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11312862049566536763136253626971056875536389061974412561828494779659084532374335287187221577338581229904728677376416137552266767265164917684276979302400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5656431024783268381568126813485528437768194530987206280914247389829542266187167643593610788669290614952364338688208068776133383632582458842138489651200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (16231524048873491463926788160553963867951579595456789103211713676932057039494034697541857034126895537385675461961525877248568282942185406985466697 : Int) * (5656431024783268381568126813485528437768194530987206280914247389829542266187167643593610788669290614952364338688208068776133383632582458842138489651200000000000 : Int) = (16231524048873491463926788160553963867951579595456789103211713676932057039494034697541857034126895537385675461961525877248568282942185406985466697 : Int) * 1 * 11312862049566536763136253626971056875536389061974412561828494779659084532374335287187221577338581229904728677376416137552266767265164917684276979302400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) / ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2)))) = N3.frac (16231524048873491463926788160553963867951579595456789103211713676932057039494034697541857034126895537385675461961525877248568282942185406985466697) (5656431024783268381568126813485528437768194530987206280914247389829542266187167643593610788669290614952364338688208068776133383632582458842138489651200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G020082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G020082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G020082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G020082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((118948921955 : Int) * 1099511627776 - (951591375639 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G020082E2LogUp - q11EdgeS005G020082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (951591375639 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (951591375639 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (951591375639 : Int) = (1 : Int) * 1099511627776 * (951591375639 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082E2LogUp - q11EdgeS005G020082E2LogDown) / q11EdgeS005G020082E2LogDown) = N3.frac (1) (951591375639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5656431024783268381568126813485528437768194530987206280914247389829542266187167643593610788669290614952364338688208068776133383632582458842138489651200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (4148049418174396813149959663222720854363342656057284606003781419208330995203922938635314578357479784298400515038019250435831147997227136484234892410880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-38665367922518643327670929496816522340276221510488514818808104085798076205304049870584727735337279122828357725064595688954057400811435784 : Int) * 5656431024783268381568126813485528437768194530987206280914247389829542266187167643593610788669290614952364338688208068776133383632582458842138489651200000000000 - (16231524048873491463926788160553963867951579595456789103211713676932057039494034697541857034126895537385675461961525877248568282942185406985466697 : Int) * 267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125) * (4148049418174396813149959663222720854363342656057284606003781419208330995203922938635314578357479784298400515038019250435831147997227136484234892410880000000000 : Int) = (-599333699686608715244623075761169591360763194813129983026586883047961618019259451001782557846147054535844241317526694185257380280884017930478581574910215780013 : Int) * 267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125 * 5656431024783268381568126813485528437768194530987206280914247389829542266187167643593610788669290614952364338688208068776133383632582458842138489651200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) / ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2))))) = N3.frac (-599333699686608715244623075761169591360763194813129983026586883047961618019259451001782557846147054535844241317526694185257380280884017930478581574910215780013) (4148049418174396813149959663222720854363342656057284606003781419208330995203922938635314578357479784298400515038019250435831147997227136484234892410880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G020082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4148049418174396813149959663222720854363342656057284606003781419208330995203922938635314578357479784298400515038019250435831147997227136484234892410880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (202541475496796719392087874180796916716960090627797099902528389609781786875191549738052469646361317592695337648340783712687067773302106273644281856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-599333699686608715244623075761169591360763194813129983026586883047961618019259451001782557846147054535844241317526694185257380280884017930478581574910215780013 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4148049418174396813149959663222720854363342656057284606003781419208330995203922938635314578357479784298400515038019250435831147997227136484234892410880000000000) * (202541475496796719392087874180796916716960090627797099902528389609781786875191549738052469646361317592695337648340783712687067773302106273644281856000000000000000000000 : Int) = (251517764569101597319359313144783864696589414472104711883206011379129880417305397523935765855925560783889881279851326541390360522860596950894229310687847832217910810279 : Int) * 4148049418174396813149959663222720854363342656057284606003781419208330995203922938635314578357479784298400515038019250435831147997227136484234892410880000000000 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) / ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2))))) + ((q11EdgeS005G020082E2LogK : Rat) * L2.lo)) = N3.frac (251517764569101597319359313144783864696589414472104711883206011379129880417305397523935765855925560783889881279851326541390360522860596950894229310687847832217910810279) (202541475496796719392087874180796916716960090627797099902528389609781786875191549738052469646361317592695337648340783712687067773302106273644281856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5656431024783268381568126813485528437768194530987206280914247389829542266187167643593610788669290614952364338688208068776133383632582458842138489651200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-38665367922518643327670929496816522340276221510488514818808104085798076205304049870584727735337279122828357725064595688954057400811435784 : Int) * 5656431024783268381568126813485528437768194530987206280914247389829542266187167643593610788669290614952364338688208068776133383632582458842138489651200000000000 + (16231524048873491463926788160553963867951579595456789103211713676932057039494034697541857034126895537385675461961525877248568282942185406985466697 : Int) * 267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125) * (62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000 : Int) = (-8990005495298773635140270919605337481071915734991854810647703196359153612587999259771869498928859897182912828061077927918697550643960800454953995544699556432861 : Int) * 267606939169900361563581510445544103318738477219132366017311068274430034938413274279064625366169152481605003741091792137014578468408203125 * 5656431024783268381568126813485528437768194530987206280914247389829542266187167643593610788669290614952364338688208068776133383632582458842138489651200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) / ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2))))) = N3.frac (-8990005495298773635140270919605337481071915734991854810647703196359153612587999259771869498928859897182912828061077927918697550643960800454953995544699556432861) (62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (951591375639 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-8990005495298773635140270919605337481071915734991854810647703196359153612587999259771869498928859897182912828061077927918697550643960800454953995544699556432861 : Int) * 951591375639 + (1 : Int) * 62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000) * (62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000 : Int) = (-8990005495233387648186748661657225380834040858537191595792136147112464741727341473284367425348153164046233658086320624016378793747960370056544665675899556432861 : Int) * 62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000 * 951591375639 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) / ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2))))) + ((q11EdgeS005G020082E2LogUp - q11EdgeS005G020082E2LogDown) / q11EdgeS005G020082E2LogDown)) = N3.frac (-8990005495233387648186748661657225380834040858537191595792136147112464741727341473284367425348153164046233658086320624016378793747960370056544665675899556432861) (62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G020082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (607624426490390158176263622542390750150880271883391299707585168829345360625574649214157408939083952778086012945022351138061203319906318820932845568000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8990005495233387648186748661657225380834040858537191595792136147112464741727341473284367425348153164046233658086320624016378793747960370056544665675899556432861 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000) * (607624426490390158176263622542390750150880271883391299707585168829345360625574649214157408939083952778086012945022351138061203319906318820932845568000000000000000000000 : Int) = (754553293707946814229631054251788609655900136517451242829672403065990012997440252477262579522856470849233016876929997029360866001359529880160314810849388168156281715723 : Int) * 62220741272615952197249394948340812815450139840859269090056721288124964928058844079529718675362196764476007725570288756537467219958407047263523386163200000000000 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) / ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2))))) + ((q11EdgeS005G020082E2LogUp - q11EdgeS005G020082E2LogDown) / q11EdgeS005G020082E2LogDown)) + ((q11EdgeS005G020082E2LogK : Rat) * L2.hi)) = N3.frac (754553293707946814229631054251788609655900136517451242829672403065990012997440252477262579522856470849233016876929997029360866001359529880160314810849388168156281715723) (607624426490390158176263622542390750150880271883391299707585168829345360625574649214157408939083952778086012945022351138061203319906318820932845568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (202541475496796719392087874180796916716960090627797099902528389609781786875191549738052469646361317592695337648340783712687067773302106273644281856000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1365383095277 : Int) * 202541475496796719392087874180796916716960090627797099902528389609781786875191549738052469646361317592695337648340783712687067773302106273644281856000000000000000000000 ≤ (251517764569101597319359313144783864696589414472104711883206011379129880417305397523935765855925560783889881279851326541390360522860596950894229310687847832217910810279 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (251517764569101597319359313144783864696589414472104711883206011379129880417305397523935765855925560783889881279851326541390360522860596950894229310687847832217910810279 : Int) * 1099511627776 < ((1365383095277 : Int)+1) * 202541475496796719392087874180796916716960090627797099902528389609781786875191549738052469646361317592695337648340783712687067773302106273644281856000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) / ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2))))) + ((q11EdgeS005G020082E2LogK : Rat) * L2.lo))) = N3.frac (1365383095277) 1099511627776 := root129_rdn_cert (1365383095277 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (607624426490390158176263622542390750150880271883391299707585168829345360625574649214157408939083952778086012945022351138061203319906318820932845568000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1365383095279 : Int)-1) * 607624426490390158176263622542390750150880271883391299707585168829345360625574649214157408939083952778086012945022351138061203319906318820932845568000000000000000000000 < (754553293707946814229631054251788609655900136517451242829672403065990012997440252477262579522856470849233016876929997029360866001359529880160314810849388168156281715723 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (754553293707946814229631054251788609655900136517451242829672403065990012997440252477262579522856470849233016876929997029360866001359529880160314810849388168156281715723 : Int) * 1099511627776 ≤ (1365383095279 : Int) * 607624426490390158176263622542390750150880271883391299707585168829345360625574649214157408939083952778086012945022351138061203319906318820932845568000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) / ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2))))) + ((q11EdgeS005G020082E2LogUp - q11EdgeS005G020082E2LogDown) / q11EdgeS005G020082E2LogDown)) + ((q11EdgeS005G020082E2LogK : Rat) * L2.hi))) = N3.frac (1365383095279) 1099511627776 := root129_rup_cert (1365383095279 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G020082E2LogPositive.lo = N3.frac (1365383095277) (1099511627776) := by simp only [q11EdgeS005G020082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G020082E2LogPositive.hi = N3.frac (1365383095279) (1099511627776) := by simp only [q11EdgeS005G020082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1365383095277 : Int) * 1099511627776 = (1365383095277 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) / ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2))))) + ((q11EdgeS005G020082E2LogK : Rat) * L2.lo))) = q11EdgeS005G020082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1365383095279 : Int) * 1099511627776 = (1365383095279 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G020082E2LogY * q11EdgeS005G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082E2LogY) * q11EdgeS005G020082E2LogP6) / ((1 : Rat) - (q11EdgeS005G020082E2LogY ^ 2))))) + ((q11EdgeS005G020082E2LogUp - q11EdgeS005G020082E2LogDown) / q11EdgeS005G020082E2LogDown)) + ((q11EdgeS005G020082E2LogK : Rat) * L2.hi))) = q11EdgeS005G020082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G020082E2LogValue : QI := ⟨((1365383095277 : Rat) / 1099511627776), ((1365383095279 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082E2LogValue_exact : logI q11EdgeS005G020082E2LogArgument = q11EdgeS005G020082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082E2LogArgument q11EdgeS005G020082E2LogK q11EdgeS005G020082E2LogPositive q11EdgeS005G020082E2LogValue q11EdgeS005G020082E2LogK_exact q11EdgeS005G020082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E2LogArgument = N3.frac (1923916001987022001337567401960417015563325201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (1923916001987022001337567401960417015563325201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082E2LogPositive.lo = N3.frac (1365383095277) (1099511627776) := by simp only [q11EdgeS005G020082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082E2LogPositive.hi = N3.frac (1365383095279) (1099511627776) := by simp only [q11EdgeS005G020082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082E2LogValue.lo = N3.frac (1365383095277) (1099511627776) := by simp only [q11EdgeS005G020082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082E2LogValue.hi = N3.frac (1365383095279) (1099511627776) := by simp only [q11EdgeS005G020082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1365383095277 : Int) * 1099511627776 = (1365383095277 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082E2LogPositive.lo = q11EdgeS005G020082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1365383095279 : Int) * 1099511627776 = (1365383095279 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082E2LogPositive.hi = q11EdgeS005G020082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082E2AtanMagnitude : Rat := ((37906333389942149717399 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082E2AtanReduced : Rat := ((22068663097650000000000 : Rat) / 37906333389942149717399)
def q11EdgeS005G020082E2AtanRatio : Rat := ((6230992805357850282601 : Rat) / 97881329877534299434798)
def q11EdgeS005G020082E2AtanDown : Rat := ((17498355025 : Rat) / 274877906944)
def q11EdgeS005G020082E2AtanUp : Rat := ((69993420101 : Rat) / 1099511627776)
def q11EdgeS005G020082E2AtanIndex : Nat := 2
theorem q11EdgeS005G020082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082E2AtanArgument = q11EdgeS005G020082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082E2AtanArgument = N3.frac (-37906333389942149717399) (22068663097650000000000) := by simp only [q11EdgeS005G020082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-37906333389942149717399 : Int) * 1 < (0 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G020082E2AtanArgument) = N3.frac (37906333389942149717399) (22068663097650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-37906333389942149717399) (22068663097650000000000))
  have hBridge8 : q11EdgeS005G020082E2AtanMagnitude = N3.frac (37906333389942149717399) (22068663097650000000000) := by simp only [q11EdgeS005G020082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (37906333389942149717399 : Int) * 22068663097650000000000 = (37906333389942149717399 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G020082E2AtanArgument) = q11EdgeS005G020082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G020082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082E2AtanMagnitude = q11EdgeS005G020082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G020082E2AtanMagnitude = N3.frac (37906333389942149717399) (22068663097650000000000) := by simp only [q11EdgeS005G020082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 22068663097650000000000 < (37906333389942149717399 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G020082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (37906333389942149717399 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (37906333389942149717399 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 22068663097650000000000 * (37906333389942149717399 : Int) = (22068663097650000000000 : Int) * 1 * (37906333389942149717399 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G020082E2AtanMagnitude) = N3.frac (22068663097650000000000) (37906333389942149717399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G020082E2AtanReduced = N3.frac (22068663097650000000000) (37906333389942149717399) := by simp only [q11EdgeS005G020082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (37906333389942149717399 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (37906333389942149717399 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (22068663097650000000000 : Int) * 37906333389942149717399 = (22068663097650000000000 : Int) * 37906333389942149717399 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G020082E2AtanMagnitude) = q11EdgeS005G020082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G020082E2AtanIndex_exact : atIdx q11EdgeS005G020082E2AtanReduced = q11EdgeS005G020082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G020082E2AtanReduced = N3.frac (22068663097650000000000) (37906333389942149717399) := by simp only [q11EdgeS005G020082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (37906333389942149717399 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 37906333389942149717399 ≤ (22068663097650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (37906333389942149717399 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 37906333389942149717399 ≤ (22068663097650000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (37906333389942149717399 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (22068663097650000000000 : Int) * 8 < (5 : Int) * 37906333389942149717399 := by decide +kernel
  have hBridge37 : q11EdgeS005G020082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G020082E2AtanIndex]
theorem q11EdgeS005G020082E2AtanRatio_exact : (q11EdgeS005G020082E2AtanReduced - (q11EdgeS005G020082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082E2AtanReduced * ((q11EdgeS005G020082E2AtanIndex : Rat) / 4)) = q11EdgeS005G020082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G020082E2AtanReduced = N3.frac (22068663097650000000000) (37906333389942149717399) := by simp only [q11EdgeS005G020082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G020082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G020082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G020082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37906333389942149717399 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75812666779884299434798 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((22068663097650000000000 : Int) * 2 - (1 : Int) * 37906333389942149717399) * (75812666779884299434798 : Int) = (6230992805357850282601 : Int) * 37906333389942149717399 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082E2AtanReduced - ((q11EdgeS005G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6230992805357850282601) (75812666779884299434798) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37906333389942149717399 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37906333389942149717399 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22068663097650000000000 : Int) * (1 : Int) * (37906333389942149717399 : Int) = (11034331548825000000000 : Int) * 37906333389942149717399 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082E2AtanReduced * ((q11EdgeS005G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (11034331548825000000000) (37906333389942149717399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (37906333389942149717399 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37906333389942149717399 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 37906333389942149717399 + (11034331548825000000000 : Int) * 1) * (37906333389942149717399 : Int) = (48940664938767149717399 : Int) * 1 * 37906333389942149717399 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082E2AtanReduced * ((q11EdgeS005G020082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (48940664938767149717399) (37906333389942149717399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (75812666779884299434798 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (37906333389942149717399 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97881329877534299434798 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48940664938767149717399 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (6230992805357850282601 : Int) * 37906333389942149717399 * (97881329877534299434798 : Int) = (6230992805357850282601 : Int) * 75812666779884299434798 * (48940664938767149717399 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082E2AtanReduced - ((q11EdgeS005G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082E2AtanReduced * ((q11EdgeS005G020082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6230992805357850282601) (97881329877534299434798) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082E2AtanRatio = N3.frac (6230992805357850282601) (97881329877534299434798) := by simp only [q11EdgeS005G020082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (97881329877534299434798 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (97881329877534299434798 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (6230992805357850282601 : Int) * 97881329877534299434798 = (6230992805357850282601 : Int) * 97881329877534299434798 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082E2AtanReduced - ((q11EdgeS005G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082E2AtanReduced * ((q11EdgeS005G020082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082E2AtanDown_exact : rdn q11EdgeS005G020082E2AtanRatio = q11EdgeS005G020082E2AtanDown := by
  have hBridge1 : q11EdgeS005G020082E2AtanRatio = N3.frac (6230992805357850282601) (97881329877534299434798) := by simp only [q11EdgeS005G020082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (97881329877534299434798 : Nat) := by decide +kernel
  have hInt3 : (69993420100 : Int) * 97881329877534299434798 ≤ (6230992805357850282601 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6230992805357850282601 : Int) * 1099511627776 < ((69993420100 : Int)+1) * 97881329877534299434798 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082E2AtanRatio) = N3.frac (69993420100) 1099511627776 := root129_rdn_cert (69993420100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (69993420100 : Int) * 274877906944 = (17498355025 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082E2AtanRatio) = q11EdgeS005G020082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082E2AtanUp_exact : rup q11EdgeS005G020082E2AtanRatio = q11EdgeS005G020082E2AtanUp := by
  have hBridge1 : q11EdgeS005G020082E2AtanRatio = N3.frac (6230992805357850282601) (97881329877534299434798) := by simp only [q11EdgeS005G020082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (97881329877534299434798 : Nat) := by decide +kernel
  have hInt3 : ((69993420101 : Int)-1) * 97881329877534299434798 < (6230992805357850282601 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6230992805357850282601 : Int) * 1099511627776 ≤ (69993420101 : Int) * 97881329877534299434798 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082E2AtanRatio) = N3.frac (69993420101) 1099511627776 := root129_rup_cert (69993420101 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082E2AtanUp = N3.frac (69993420101) (1099511627776) := by simp only [q11EdgeS005G020082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (69993420101 : Int) * 1099511627776 = (69993420101 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082E2AtanRatio) = q11EdgeS005G020082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082E2AtanH0 : Rat := ((1704299694834837322872371546184998000355184604271097406840931482692877085189580811889223641638918672412093314747994593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS005G020082E2AtanH1 : Rat := ((7510631654598953691664991348477808756688381448328932157680738666286269159529913517163627035071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS005G020082E2AtanH2 : Rat := ((298069322254347857251875638671199099081423557327345178887839417393060133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G020082E2AtanH3 : Rat := ((563414578875137118297702472273448492046380852479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G020082E2AtanH4 : Rat := ((828380769127829072854871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G020082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082E2AtanP1 : Rat := ((306192428580942750625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G020082E2AtanP2 : Rat := ((93753803320295727023229014503740937890625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G020082E2AtanP3 : Rat := ((28706704727341402717715561896256459810838946998096972900390625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G020082E2AtanP4 : Rat := ((8789775637020694088744531648674578484543866551244168569773849694426513824462890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G020082E2AtanP5 : Rat := ((2691362748980969445225349221192438236967422732156796277973062253759104811163312949480247592926025390625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G020082E2AtanP6 : Rat := ((824074896302765238550028490473116368552831135095763249590256718587085314589752391660084579477912039485597670078277587890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G020082E2AtanH6_exact : hsum (-q11EdgeS005G020082E2AtanDown ^ 2) 6 0 = q11EdgeS005G020082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge8 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (-306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082E2AtanH5_exact : hsum (-q11EdgeS005G020082E2AtanDown ^ 2) 5 1 = q11EdgeS005G020082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge8 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (-306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-306192428580942750625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH6)) = q11EdgeS005G020082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E2AtanDown ^ 2) 5 0 q11EdgeS005G020082E2AtanH6 q11EdgeS005G020082E2AtanH5 q11EdgeS005G020082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4d413dc3b46f13c9 : q11EdgeS005G020082E2AtanH4 = N3.frac (828380769127829072854871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanH4_exact : hsum (-q11EdgeS005G020082E2AtanDown ^ 2) 4 2 = q11EdgeS005G020082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge8 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (-306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E2AtanH4 = N3.frac (828380769127829072854871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4d413dc3b46f13c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-306192428580942750625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-306192428580942750625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH5) = N3.frac (-306192428580942750625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-306192428580942750625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828380769127829072854871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH5)) = N3.frac (828380769127829072854871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828380769127829072854871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828380769127829072854871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH5)) = q11EdgeS005G020082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E2AtanDown ^ 2) 4 1 q11EdgeS005G020082E2AtanH5 q11EdgeS005G020082E2AtanH4 q11EdgeS005G020082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5e38bd69742568b9 : q11EdgeS005G020082E2AtanH3 = N3.frac (563414578875137118297702472273448492046380852479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanH3_exact : hsum (-q11EdgeS005G020082E2AtanDown ^ 2) 3 3 = q11EdgeS005G020082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge8 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (-306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E2AtanH3 = N3.frac (563414578875137118297702472273448492046380852479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5e38bd69742568b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E2AtanH4 = N3.frac (828380769127829072854871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4d413dc3b46f13c9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-306192428580942750625 : Int) * (828380769127829072854871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-253643919488999228768395946935940280169544375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH4) = N3.frac (-253643919488999228768395946935940280169544375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-253643919488999228768395946935940280169544375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563414578875137118297702472273448492046380852479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH4)) = N3.frac (563414578875137118297702472273448492046380852479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563414578875137118297702472273448492046380852479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563414578875137118297702472273448492046380852479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH4)) = q11EdgeS005G020082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E2AtanDown ^ 2) 3 2 q11EdgeS005G020082E2AtanH4 q11EdgeS005G020082E2AtanH3 q11EdgeS005G020082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_67dabafd29be7dd5 : q11EdgeS005G020082E2AtanH2 = N3.frac (298069322254347857251875638671199099081423557327345178887839417393060133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanH2_exact : hsum (-q11EdgeS005G020082E2AtanDown ^ 2) 2 4 = q11EdgeS005G020082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge8 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (-306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E2AtanH2 = N3.frac (298069322254347857251875638671199099081423557327345178887839417393060133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_67dabafd29be7dd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E2AtanH3 = N3.frac (563414578875137118297702472273448492046380852479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5e38bd69742568b9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-306192428580942750625 : Int) * (563414578875137118297702472273448492046380852479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-172513278203687358278444922734913165573020005956937756527482610049375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH3) = N3.frac (-172513278203687358278444922734913165573020005956937756527482610049375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-172513278203687358278444922734913165573020005956937756527482610049375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298069322254347857251875638671199099081423557327345178887839417393060133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH3)) = N3.frac (298069322254347857251875638671199099081423557327345178887839417393060133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298069322254347857251875638671199099081423557327345178887839417393060133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298069322254347857251875638671199099081423557327345178887839417393060133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH3)) = q11EdgeS005G020082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E2AtanDown ^ 2) 2 3 q11EdgeS005G020082E2AtanH3 q11EdgeS005G020082E2AtanH2 q11EdgeS005G020082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_149e1145c378bc04 : q11EdgeS005G020082E2AtanH1 = N3.frac (7510631654598953691664991348477808756688381448328932157680738666286269159529913517163627035071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanH1_exact : hsum (-q11EdgeS005G020082E2AtanDown ^ 2) 1 5 = q11EdgeS005G020082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge8 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (-306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E2AtanH1 = N3.frac (7510631654598953691664991348477808756688381448328932157680738666286269159529913517163627035071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_149e1145c378bc04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E2AtanH2 = N3.frac (298069322254347857251875638671199099081423557327345178887839417393060133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_67dabafd29be7dd5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-306192428580942750625 : Int) * (298069322254347857251875638671199099081423557327345178887839417393060133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-18253313933306883183183915883252926557845734660368224670436434527524124395378948890209666625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH2) = N3.frac (-18253313933306883183183915883252926557845734660368224670436434527524124395378948890209666625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-18253313933306883183183915883252926557845734660368224670436434527524124395378948890209666625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7510631654598953691664991348477808756688381448328932157680738666286269159529913517163627035071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH2)) = N3.frac (7510631654598953691664991348477808756688381448328932157680738666286269159529913517163627035071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7510631654598953691664991348477808756688381448328932157680738666286269159529913517163627035071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7510631654598953691664991348477808756688381448328932157680738666286269159529913517163627035071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH2)) = q11EdgeS005G020082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E2AtanDown ^ 2) 1 4 q11EdgeS005G020082E2AtanH2 q11EdgeS005G020082E2AtanH1 q11EdgeS005G020082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9112ed733ec1ba42 : q11EdgeS005G020082E2AtanH0 = N3.frac (1704299694834837322872371546184998000355184604271097406840931482692877085189580811889223641638918672412093314747994593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanH0_exact : hsum (-q11EdgeS005G020082E2AtanDown ^ 2) 0 6 = q11EdgeS005G020082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge8 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (-306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E2AtanH0 = N3.frac (1704299694834837322872371546184998000355184604271097406840931482692877085189580811889223641638918672412093314747994593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9112ed733ec1ba42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E2AtanH1 = N3.frac (7510631654598953691664991348477808756688381448328932157680738666286269159529913517163627035071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_149e1145c378bc04
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-306192428580942750625 : Int) * (7510631654598953691664991348477808756688381448328932157680738666286269159529913517163627035071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-2299698546498558009464378152472272577331602880937251964578975378515739038392122717656765525784236280343760082169375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH1) = N3.frac (-2299698546498558009464378152472272577331602880937251964578975378515739038392122717656765525784236280343760082169375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-2299698546498558009464378152472272577331602880937251964578975378515739038392122717656765525784236280343760082169375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1704299694834837322872371546184998000355184604271097406840931482692877085189580811889223641638918672412093314747994593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH1)) = N3.frac (1704299694834837322872371546184998000355184604271097406840931482692877085189580811889223641638918672412093314747994593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1704299694834837322872371546184998000355184604271097406840931482692877085189580811889223641638918672412093314747994593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1704299694834837322872371546184998000355184604271097406840931482692877085189580811889223641638918672412093314747994593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082E2AtanDown ^ 2)) * q11EdgeS005G020082E2AtanH1)) = q11EdgeS005G020082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E2AtanDown ^ 2) 0 5 q11EdgeS005G020082E2AtanH1 q11EdgeS005G020082E2AtanH0 q11EdgeS005G020082E2AtanH1_exact hBridge33
theorem q11EdgeS005G020082E2AtanP0_exact : (q11EdgeS005G020082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G020082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1e9f2353dd8b7a7d : q11EdgeS005G020082E2AtanP1 = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanP1_exact : (q11EdgeS005G020082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G020082E2AtanP1 = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1e9f2353dd8b7a7d
  have hBridge2 : q11EdgeS005G020082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge10 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (306192428580942750625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E2AtanP0 * (q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306192428580942750625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (306192428580942750625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E2AtanP0 * (q11EdgeS005G020082E2AtanDown ^ 2)) = q11EdgeS005G020082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2AtanDown ^ 2) 0 q11EdgeS005G020082E2AtanP0 q11EdgeS005G020082E2AtanP1 q11EdgeS005G020082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2322dc8208f9d7db : q11EdgeS005G020082E2AtanP2 = N3.frac (93753803320295727023229014503740937890625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanP2_exact : (q11EdgeS005G020082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G020082E2AtanP2 = N3.frac (93753803320295727023229014503740937890625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2322dc8208f9d7db
  have hBridge2 : q11EdgeS005G020082E2AtanP1 = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1e9f2353dd8b7a7d
  have hBridge3 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge10 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306192428580942750625 : Int) * (306192428580942750625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (93753803320295727023229014503740937890625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E2AtanP1 * (q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (93753803320295727023229014503740937890625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93753803320295727023229014503740937890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (93753803320295727023229014503740937890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E2AtanP1 * (q11EdgeS005G020082E2AtanDown ^ 2)) = q11EdgeS005G020082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2AtanDown ^ 2) 1 q11EdgeS005G020082E2AtanP1 q11EdgeS005G020082E2AtanP2 q11EdgeS005G020082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8e50f49636e801d3 : q11EdgeS005G020082E2AtanP3 = N3.frac (28706704727341402717715561896256459810838946998096972900390625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanP3_exact : (q11EdgeS005G020082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G020082E2AtanP3 = N3.frac (28706704727341402717715561896256459810838946998096972900390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e50f49636e801d3
  have hBridge2 : q11EdgeS005G020082E2AtanP2 = N3.frac (93753803320295727023229014503740937890625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2322dc8208f9d7db
  have hBridge3 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge10 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93753803320295727023229014503740937890625 : Int) * (306192428580942750625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (28706704727341402717715561896256459810838946998096972900390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E2AtanP2 * (q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (28706704727341402717715561896256459810838946998096972900390625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28706704727341402717715561896256459810838946998096972900390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (28706704727341402717715561896256459810838946998096972900390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E2AtanP2 * (q11EdgeS005G020082E2AtanDown ^ 2)) = q11EdgeS005G020082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2AtanDown ^ 2) 2 q11EdgeS005G020082E2AtanP2 q11EdgeS005G020082E2AtanP3 q11EdgeS005G020082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_878e35d4a6f36d83 : q11EdgeS005G020082E2AtanP4 = N3.frac (8789775637020694088744531648674578484543866551244168569773849694426513824462890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanP4_exact : (q11EdgeS005G020082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G020082E2AtanP4 = N3.frac (8789775637020694088744531648674578484543866551244168569773849694426513824462890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_878e35d4a6f36d83
  have hBridge2 : q11EdgeS005G020082E2AtanP3 = N3.frac (28706704727341402717715561896256459810838946998096972900390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e50f49636e801d3
  have hBridge3 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge10 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28706704727341402717715561896256459810838946998096972900390625 : Int) * (306192428580942750625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (8789775637020694088744531648674578484543866551244168569773849694426513824462890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E2AtanP3 * (q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (8789775637020694088744531648674578484543866551244168569773849694426513824462890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8789775637020694088744531648674578484543866551244168569773849694426513824462890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (8789775637020694088744531648674578484543866551244168569773849694426513824462890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E2AtanP3 * (q11EdgeS005G020082E2AtanDown ^ 2)) = q11EdgeS005G020082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2AtanDown ^ 2) 3 q11EdgeS005G020082E2AtanP3 q11EdgeS005G020082E2AtanP4 q11EdgeS005G020082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce247aaf52295b32 : q11EdgeS005G020082E2AtanP5 = N3.frac (2691362748980969445225349221192438236967422732156796277973062253759104811163312949480247592926025390625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanP5_exact : (q11EdgeS005G020082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G020082E2AtanP5 = N3.frac (2691362748980969445225349221192438236967422732156796277973062253759104811163312949480247592926025390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ce247aaf52295b32
  have hBridge2 : q11EdgeS005G020082E2AtanP4 = N3.frac (8789775637020694088744531648674578484543866551244168569773849694426513824462890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_878e35d4a6f36d83
  have hBridge3 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge10 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8789775637020694088744531648674578484543866551244168569773849694426513824462890625 : Int) * (306192428580942750625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2691362748980969445225349221192438236967422732156796277973062253759104811163312949480247592926025390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E2AtanP4 * (q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (2691362748980969445225349221192438236967422732156796277973062253759104811163312949480247592926025390625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2691362748980969445225349221192438236967422732156796277973062253759104811163312949480247592926025390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2691362748980969445225349221192438236967422732156796277973062253759104811163312949480247592926025390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E2AtanP4 * (q11EdgeS005G020082E2AtanDown ^ 2)) = q11EdgeS005G020082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2AtanDown ^ 2) 4 q11EdgeS005G020082E2AtanP4 q11EdgeS005G020082E2AtanP5 q11EdgeS005G020082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1b4c79a470003912 : q11EdgeS005G020082E2AtanP6 = N3.frac (824074896302765238550028490473116368552831135095763249590256718587085314589752391660084579477912039485597670078277587890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanP6_exact : (q11EdgeS005G020082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G020082E2AtanP6 = N3.frac (824074896302765238550028490473116368552831135095763249590256718587085314589752391660084579477912039485597670078277587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1b4c79a470003912
  have hBridge2 : q11EdgeS005G020082E2AtanP5 = N3.frac (2691362748980969445225349221192438236967422732156796277973062253759104811163312949480247592926025390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ce247aaf52295b32
  have hBridge3 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17498355025 : Int) * (17498355025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306192428580942750625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E2AtanDown ^ 2) = (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanDown) := pow_two q11EdgeS005G020082E2AtanDown
  have hBridge10 : (q11EdgeS005G020082E2AtanDown ^ 2) = N3.frac (306192428580942750625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2691362748980969445225349221192438236967422732156796277973062253759104811163312949480247592926025390625 : Int) * (306192428580942750625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (824074896302765238550028490473116368552831135095763249590256718587085314589752391660084579477912039485597670078277587890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E2AtanP5 * (q11EdgeS005G020082E2AtanDown ^ 2)) = N3.frac (824074896302765238550028490473116368552831135095763249590256718587085314589752391660084579477912039485597670078277587890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (824074896302765238550028490473116368552831135095763249590256718587085314589752391660084579477912039485597670078277587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (824074896302765238550028490473116368552831135095763249590256718587085314589752391660084579477912039485597670078277587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E2AtanP5 * (q11EdgeS005G020082E2AtanDown ^ 2)) = q11EdgeS005G020082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E2AtanDown ^ 2) 5 q11EdgeS005G020082E2AtanP5 q11EdgeS005G020082E2AtanP6 q11EdgeS005G020082E2AtanP5_exact hBridge19
def q11EdgeS005G020082E2AtanSeries : QI := ⟨((29293159256603341459008749658946201796870492939032145751450849352300272671755668178230505074461987093103699570449309414210991920927478720944945380852475 : Rat) / (9009 * 2 ^ 494)), ((29293159257022439209365985833914170981546970767932353888222454150477295708543454477886383107746921514218641732041013146026324253469476314778372633656581 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G020082E2AtanShifted : QI := ⟨((115839533865983615895082228032020914077756563580204442899162892901284609734668807891321516839672707775355634419055609743041288700799624859874679295395783950078007309367 : Rat) / (4295825958251953125 * 2 ^ 494)), ((23167906773236691455118322537571556427964485746399937961916743252268254823977952484421132760102535213876466933381374112894563655605003933056830171049159240818549693429 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G020082E2AtanPositive : QI := ⟨((45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259 : Rat) / (859165191650390625 * 2 ^ 494)), ((229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G020082E2AtanValue : QI := ⟨((-1147423787217 : Rat) / 1099511627776), ((-1147423787215 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0965a8d24c1dd500 : q11EdgeS005G020082E2AtanSeries.lo = N3.frac (29293159256603341459008749658946201796870492939032145751450849352300272671755668178230505074461987093103699570449309414210991920927478720944945380852475) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d85c86fda47a3e6 : q11EdgeS005G020082E2AtanSeries.hi = N3.frac (29293159257022439209365985833914170981546970767932353888222454150477295708543454477886383107746921514218641732041013146026324253469476314778372633656581) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanSeries_exact : atser q11EdgeS005G020082E2AtanRatio = q11EdgeS005G020082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082E2AtanRatio q11EdgeS005G020082E2AtanDown q11EdgeS005G020082E2AtanUp q11EdgeS005G020082E2AtanH0 q11EdgeS005G020082E2AtanP6 q11EdgeS005G020082E2AtanSeries
    q11EdgeS005G020082E2AtanDown_exact q11EdgeS005G020082E2AtanUp_exact q11EdgeS005G020082E2AtanH0_exact q11EdgeS005G020082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E2AtanDown = N3.frac (17498355025) (274877906944) := by simp only [q11EdgeS005G020082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082E2AtanUp = N3.frac (69993420101) (1099511627776) := by simp only [q11EdgeS005G020082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082E2AtanH0 = N3.frac (1704299694834837322872371546184998000355184604271097406840931482692877085189580811889223641638918672412093314747994593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9112ed733ec1ba42
  have hBridge7 : q11EdgeS005G020082E2AtanP6 = N3.frac (824074896302765238550028490473116368552831135095763249590256718587085314589752391660084579477912039485597670078277587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1b4c79a470003912
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (17498355025 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G020082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (17498355025 : Int) * (1704299694834837322872371546184998000355184604271097406840931482692877085189580811889223641638918672412093314747994593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (29822441129219142213741310078853279339130096304949793771259482785859606275334454477365376253021171786968481924889477795094379825 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanH0) = N3.frac (29822441129219142213741310078853279339130096304949793771259482785859606275334454477365376253021171786968481924889477795094379825) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17498355025 : Int) * (824074896302765238550028490473116368552831135095763249590256718587085314589752391660084579477912039485597670078277587890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (14419955102695846033377214750163420435076184670779402714677997842728335214655299576111009093232334012640806405342520773410797119140625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanP6) = N3.frac (14419955102695846033377214750163420435076184670779402714677997842728335214655299576111009093232334012640806405342520773410797119140625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (14419955102695846033377214750163420435076184670779402714677997842728335214655299576111009093232334012640806405342520773410797119140625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (14419955102695846033377214750163420435076184670779402714677997842728335214655299576111009093232334012640806405342520773410797119140625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanP6) / (13 : Rat)) = N3.frac (14419955102695846033377214750163420435076184670779402714677997842728335214655299576111009093232334012640806405342520773410797119140625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((29822441129219142213741310078853279339130096304949793771259482785859606275334454477365376253021171786968481924889477795094379825 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (14419955102695846033377214750163420435076184670779402714677997842728335214655299576111009093232334012640806405342520773410797119140625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (29293159256603341459008749658946201796870492939032145751450849352300272671755668178230505074461987093103699570449309414210991920927478720944945380852475 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanH0) - ((q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanP6) / (13 : Rat))) = N3.frac (29293159256603341459008749658946201796870492939032145751450849352300272671755668178230505074461987093103699570449309414210991920927478720944945380852475) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((29822441129219142213741310078853279339130096304949793771259482785859606275334454477365376253021171786968481924889477795094379825 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (14419955102695846033377214750163420435076184670779402714677997842728335214655299576111009093232334012640806405342520773410797119140625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (29293159256603361445066521995388804057690136665532868767042803052552435215460678199703112586707199582962302790464250934368669725661270668309752509758725 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanH0) + ((q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanP6) / (13 : Rat))) = N3.frac (29293159256603361445066521995388804057690136665532868767042803052552435215460678199703112586707199582962302790464250934368669725661270668309752509758725) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((69993420101 : Int) * 274877906944 - (17498355025 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G020082E2AtanUp - q11EdgeS005G020082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((29293159256603361445066521995388804057690136665532868767042803052552435215460678199703112586707199582962302790464250934368669725661270668309752509758725 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (29293159257022439209365985833914170981546970767932353888222454150477295708543454477886383107746921514218641732041013146026324253469476314778372633656581 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanH0) + ((q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G020082E2AtanUp - q11EdgeS005G020082E2AtanDown)) = N3.frac (29293159257022439209365985833914170981546970767932353888222454150477295708543454477886383107746921514218641732041013146026324253469476314778372633656581) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G020082E2AtanSeries.lo = N3.frac (29293159256603341459008749658946201796870492939032145751450849352300272671755668178230505074461987093103699570449309414210991920927478720944945380852475) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0965a8d24c1dd500
  have hBridge52 : q11EdgeS005G020082E2AtanSeries.hi = N3.frac (29293159257022439209365985833914170981546970767932353888222454150477295708543454477886383107746921514218641732041013146026324253469476314778372633656581) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d85c86fda47a3e6
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (29293159256603341459008749658946201796870492939032145751450849352300272671755668178230505074461987093103699570449309414210991920927478720944945380852475 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (29293159256603341459008749658946201796870492939032145751450849352300272671755668178230505074461987093103699570449309414210991920927478720944945380852475 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanH0) - ((q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanP6) / (13 : Rat))) = q11EdgeS005G020082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (29293159257022439209365985833914170981546970767932353888222454150477295708543454477886383107746921514218641732041013146026324253469476314778372633656581 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (29293159257022439209365985833914170981546970767932353888222454150477295708543454477886383107746921514218641732041013146026324253469476314778372633656581 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanH0) + ((q11EdgeS005G020082E2AtanDown * q11EdgeS005G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G020082E2AtanUp - q11EdgeS005G020082E2AtanDown)) = q11EdgeS005G020082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5a906d36c3fe998f : q11EdgeS005G020082E2AtanShifted.lo = N3.frac (115839533865983615895082228032020914077756563580204442899162892901284609734668807891321516839672707775355634419055609743041288700799624859874679295395783950078007309367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0e0521966330492 : q11EdgeS005G020082E2AtanShifted.hi = N3.frac (23167906773236691455118322537571556427964485746399937961916743252268254823977952484421132760102535213876466933381374112894563655605003933056830171049159240818549693429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanShifted_exact : atanS q11EdgeS005G020082E2AtanReduced = q11EdgeS005G020082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082E2AtanReduced q11EdgeS005G020082E2AtanRatio q11EdgeS005G020082E2AtanIndex q11EdgeS005G020082E2AtanSeries q11EdgeS005G020082E2AtanShifted
    q11EdgeS005G020082E2AtanIndex_exact q11EdgeS005G020082E2AtanRatio_exact q11EdgeS005G020082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082E2AtanSeries.lo = N3.frac (29293159256603341459008749658946201796870492939032145751450849352300272671755668178230505074461987093103699570449309414210991920927478720944945380852475) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0965a8d24c1dd500
  have hBridge9 : q11EdgeS005G020082E2AtanSeries.hi = N3.frac (29293159257022439209365985833914170981546970767932353888222454150477295708543454477886383107746921514218641732041013146026324253469476314778372633656581) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d85c86fda47a3e6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (29293159256603341459008749658946201796870492939032145751450849352300272671755668178230505074461987093103699570449309414210991920927478720944945380852475 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (115839533865983615895082228032020914077756563580204442899162892901284609734668807891321516839672707775355634419055609743041288700799624859874679295395783950078007309367 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G020082E2AtanSeries.lo) = N3.frac (115839533865983615895082228032020914077756563580204442899162892901284609734668807891321516839672707775355634419055609743041288700799624859874679295395783950078007309367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (29293159257022439209365985833914170981546970767932353888222454150477295708543454477886383107746921514218641732041013146026324253469476314778372633656581 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (23167906773236691455118322537571556427964485746399937961916743252268254823977952484421132760102535213876466933381374112894563655605003933056830171049159240818549693429 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G020082E2AtanSeries.hi) = N3.frac (23167906773236691455118322537571556427964485746399937961916743252268254823977952484421132760102535213876466933381374112894563655605003933056830171049159240818549693429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082E2AtanShifted.lo = N3.frac (115839533865983615895082228032020914077756563580204442899162892901284609734668807891321516839672707775355634419055609743041288700799624859874679295395783950078007309367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a906d36c3fe998f
  have hBridge21 : q11EdgeS005G020082E2AtanShifted.hi = N3.frac (23167906773236691455118322537571556427964485746399937961916743252268254823977952484421132760102535213876466933381374112894563655605003933056830171049159240818549693429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0e0521966330492
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (115839533865983615895082228032020914077756563580204442899162892901284609734668807891321516839672707775355634419055609743041288700799624859874679295395783950078007309367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (115839533865983615895082228032020914077756563580204442899162892901284609734668807891321516839672707775355634419055609743041288700799624859874679295395783950078007309367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G020082E2AtanSeries.lo) = q11EdgeS005G020082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (23167906773236691455118322537571556427964485746399937961916743252268254823977952484421132760102535213876466933381374112894563655605003933056830171049159240818549693429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (23167906773236691455118322537571556427964485746399937961916743252268254823977952484421132760102535213876466933381374112894563655605003933056830171049159240818549693429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G020082E2AtanSeries.hi) = q11EdgeS005G020082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_87a342e7f1fd0b27 : q11EdgeS005G020082E2AtanPositive.lo = N3.frac (45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a65d4c753c45ae9 : q11EdgeS005G020082E2AtanPositive.hi = N3.frac (229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E2AtanPositive_exact : atanP q11EdgeS005G020082E2AtanMagnitude = q11EdgeS005G020082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082E2AtanMagnitude q11EdgeS005G020082E2AtanReduced q11EdgeS005G020082E2AtanShifted q11EdgeS005G020082E2AtanPositive
    q11EdgeS005G020082E2AtanReduced_exact q11EdgeS005G020082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E2AtanMagnitude = N3.frac (37906333389942149717399) (22068663097650000000000) := by simp only [q11EdgeS005G020082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 22068663097650000000000 < (37906333389942149717399 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G020082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G020082E2AtanShifted.lo = N3.frac (115839533865983615895082228032020914077756563580204442899162892901284609734668807891321516839672707775355634419055609743041288700799624859874679295395783950078007309367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a906d36c3fe998f
  have hBridge24 : q11EdgeS005G020082E2AtanShifted.hi = N3.frac (23167906773236691455118322537571556427964485746399937961916743252268254823977952484421132760102535213876466933381374112894563655605003933056830171049159240818549693429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0e0521966330492
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (23167906773236691455118322537571556427964485746399937961916743252268254823977952484421132760102535213876466933381374112894563655605003933056830171049159240818549693429 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082E2AtanShifted.hi) = N3.frac (45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (115839533865983615895082228032020914077756563580204442899162892901284609734668807891321516839672707775355634419055609743041288700799624859874679295395783950078007309367 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082E2AtanShifted.lo) = N3.frac (229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G020082E2AtanPositive.lo = N3.frac (45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87a342e7f1fd0b27
  have hBridge46 : q11EdgeS005G020082E2AtanPositive.hi = N3.frac (229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a65d4c753c45ae9
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082E2AtanShifted.hi) = q11EdgeS005G020082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082E2AtanShifted.lo) = q11EdgeS005G020082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G020082E2AtanValue_exact : atanI q11EdgeS005G020082E2AtanArgument = q11EdgeS005G020082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082E2AtanArgument q11EdgeS005G020082E2AtanMagnitude q11EdgeS005G020082E2AtanPositive q11EdgeS005G020082E2AtanValue
    q11EdgeS005G020082E2AtanMagnitude_exact q11EdgeS005G020082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E2AtanArgument = N3.frac (-37906333389942149717399) (22068663097650000000000) := by simp only [q11EdgeS005G020082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-37906333389942149717399 : Int) * 1 < (0 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082E2AtanPositive.lo = N3.frac (45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87a342e7f1fd0b27
  have hBridge10 : q11EdgeS005G020082E2AtanPositive.hi = N3.frac (229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a65d4c753c45ae9
  have hBridge11 : (-q11EdgeS005G020082E2AtanPositive.hi) = N3.frac (-229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1147423787217 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78023229943827652107684846890482493130096905788530029784764478520757921029343413682013508233365007204083898390053053558236663271037812856879634360553806570097802739712 rfl
  have hInt14 : (-229291818356883648406198353439776005509450349635890619592039188051160391881002097854401598382921607547118536454292257846993614301030283438176810112012001225789796256713 : Int) * 1099511627776 < ((-1147423787217 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141694212945209644865102726884569344748724349424506885044064779676624688306807121252860223661158423797313608035515323517271858704702094661279492167446193429902197260287 rfl
  have hBridge15 : (rdn (-q11EdgeS005G020082E2AtanPositive.hi)) = N3.frac (-1147423787217) 1099511627776 := root129_rdn_cert (-1147423787217 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G020082E2AtanPositive.lo) = N3.frac (-45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1147423787215 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (-45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15606741968715258905347637650368111543149117467348706303034547502741799145009265365044498136889879769101030774239119714266321951347087523982710828864571099369508438015 rfl
  have hInt19 : (-45858363671336761404918076313898790192504109323044022698444851683007708584327399406526107675080177315683493509393675974111019438335409349477959188456657886836851893259 : Int) * 1099511627776 ≤ (-1147423787215 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28336746609092200489209877104642256032615133575258676662731304136734722722220841621930248242014806431178470510874555700835382443800893979649114476735428900630491561984 rfl
  have hBridge20 : (rup (-q11EdgeS005G020082E2AtanPositive.lo)) = N3.frac (-1147423787215) 1099511627776 := root129_rup_cert (-1147423787215 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G020082E2AtanValue.lo = N3.frac (-1147423787217) (1099511627776) := by simp only [q11EdgeS005G020082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G020082E2AtanValue.hi = N3.frac (-1147423787215) (1099511627776) := by simp only [q11EdgeS005G020082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1147423787217 : Int) * 1099511627776 = (-1147423787217 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G020082E2AtanPositive.hi)) = q11EdgeS005G020082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1147423787215 : Int) * 1099511627776 = (-1147423787215 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G020082E2AtanPositive.lo)) = q11EdgeS005G020082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G020082E2 : EV := ⟨⟨((-403914933909 : Rat) / 1099511627776), ((-25244683369 : Rat) / 68719476736)⟩, ⟨((1365383095277 : Rat) / 2199023255552), ((1365383095279 : Rat) / 2199023255552)⟩, ⟨((-1147423787217 : Rat) / 1099511627776), ((-1147423787215 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G020082E2AtU_exact : edge q11EdgeS005G020082E2U q11EdgeS005G020082Y = q11EdgeS005G020082E2 := by
  refine q11Edge082_exact q11EdgeS005G020082E2U q11EdgeS005G020082Y q11EdgeS005G020082E2LogArgument q11EdgeS005G020082E2AtanArgument q11EdgeS005G020082E2LogValue q11EdgeS005G020082E2AtanValue q11EdgeS005G020082E2
    q11EdgeS005G020082E2LogArgument_exact q11EdgeS005G020082E2AtanArgument_exact q11EdgeS005G020082E2LogValue_exact q11EdgeS005G020082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E2U = N3.frac (-37906333389942149717399) (23574241182188703245000) := by simp only [q11EdgeS005G020082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (23574241182188703245000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-37906333389942149717399 : Int) * 1 < (0 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G020082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082E2LogValue.lo = N3.frac (1365383095277) (1099511627776) := by simp only [q11EdgeS005G020082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082E2LogValue.hi = N3.frac (1365383095279) (1099511627776) := by simp only [q11EdgeS005G020082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1365383095277 : Int) * (2199023255552 : Int) = (1365383095277 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.lo) = N3.frac (1365383095277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1365383095279 : Int) * (2199023255552 : Int) = (1365383095279 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.hi) = N3.frac (1365383095279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082E2AtanValue.lo = N3.frac (-1147423787217) (1099511627776) := by simp only [q11EdgeS005G020082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082E2AtanValue.hi = N3.frac (-1147423787215) (1099511627776) := by simp only [q11EdgeS005G020082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1365383095279 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-833640160273 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.hi) - (1 : Rat)) = N3.frac (-833640160273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-37906333389942149717399 : Int) * (-833640160273 : Int) * (51840304591624631366617126666240000 : Int) = (31600241842553145096610664016689927 : Int) * 23574241182188703245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.hi) - (1 : Rat))) = N3.frac (31600241842553145096610664016689927) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (-1147423787217 : Int) * (40500237962206743255169630208 : Int) = (-39565795297377521394906328125 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082E2AtanValue.lo) = N3.frac (-39565795297377521394906328125) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((31600241842553145096610664016689927 : Int) * 40500237962206743255169630208 + (-39565795297377521394906328125 : Int) * 51840304591624631366617126666240000) * (51840304591624631366617126666240000 : Int) = (-19043976138090082288869435983310073 : Int) * 51840304591624631366617126666240000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E2AtanValue.lo)) = N3.frac (-19043976138090082288869435983310073) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1365383095277 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-833640160275 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.lo) - (1 : Rat)) = N3.frac (-833640160275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2073612183664985254664685066649600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-37906333389942149717399 : Int) * (-833640160275 : Int) * (2073612183664985254664685066649600 : Int) = (1264009673705158310535621932644989 : Int) * 23574241182188703245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.lo) - (1 : Rat))) = N3.frac (1264009673705158310535621932644989) (2073612183664985254664685066649600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (-1147423787215 : Int) * (40500237962206743255169630208 : Int) = (-39565795297308556822726171875 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082E2AtanValue.hi) = N3.frac (-39565795297308556822726171875) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2073612183664985254664685066649600 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2073612183664985254664685066649600 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1264009673705158310535621932644989 : Int) * 40500237962206743255169630208 + (-39565795297308556822726171875 : Int) * 2073612183664985254664685066649600) * (2073612183664985254664685066649600 : Int) = (-761759045517039798787958067355011 : Int) * 2073612183664985254664685066649600 * 40500237962206743255169630208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E2AtanValue.hi)) = N3.frac (-761759045517039798787958067355011) (2073612183664985254664685066649600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (51840304591624631366617126666240000 : Nat) := by decide +kernel
  have hInt79 : (-403914933909 : Int) * 51840304591624631366617126666240000 ≤ (-19043976138090082288869435983310073 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-19043976138090082288869435983310073 : Int) * 1099511627776 < ((-403914933909 : Int)+1) * 51840304591624631366617126666240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E2AtanValue.lo))) = N3.frac (-403914933909) 1099511627776 := root129_rdn_cert (-403914933909 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2073612183664985254664685066649600 : Nat) := by decide +kernel
  have hInt83 : ((-403914933904 : Int)-1) * 2073612183664985254664685066649600 < (-761759045517039798787958067355011 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-761759045517039798787958067355011 : Int) * 1099511627776 ≤ (-403914933904 : Int) * 2073612183664985254664685066649600 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E2AtanValue.hi))) = N3.frac (-403914933904) 1099511627776 := root129_rup_cert (-403914933904 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082E2.g.lo = N3.frac (-403914933909) (1099511627776) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-403914933909 : Int) * 1099511627776 = (-403914933909 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E2AtanValue.lo))) = q11EdgeS005G020082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082E2.g.hi = N3.frac (-25244683369) (68719476736) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-403914933904 : Int) * 68719476736 = (-25244683369 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E2AtanValue.hi))) = q11EdgeS005G020082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082E2.l.lo = N3.frac (1365383095277) (2199023255552) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1365383095277 : Int) * 2199023255552 = (1365383095277 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.lo) = q11EdgeS005G020082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082E2.l.hi = N3.frac (1365383095279) (2199023255552) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1365383095279 : Int) * 2199023255552 = (1365383095279 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E2LogValue.hi) = q11EdgeS005G020082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082E2.a.lo = N3.frac (-1147423787217) (1099511627776) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1147423787217 : Int) * 1099511627776 = (-1147423787217 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082E2AtanValue.lo = q11EdgeS005G020082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082E2.a.hi = N3.frac (-1147423787215) (1099511627776) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1147423787215 : Int) * 1099511627776 = (-1147423787215 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082E2AtanValue.hi = q11EdgeS005G020082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082E2_exact : edge (q11EdgeS005G020082X - 2) q11EdgeS005G020082Y = q11EdgeS005G020082E2 := by
  rw [q11EdgeS005G020082E2U_exact]
  exact q11EdgeS005G020082E2AtU_exact

end Li2Lean.P0.Q11Data
end
