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

def q11EdgeS005G020082P08U : Rat := ((-20225652503300622283649 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082P08LogArgument : Rat := ((896102910101849622132098819404320339812755201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082P08AtanArgument : Rat := ((-20225652503300622283649 : Rat) / 22068663097650000000000)
theorem q11EdgeS005G020082P08U_exact : q11EdgeS005G020082X - pinnedEdge 8 = q11EdgeS005G020082P08U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 32 - (40 : Int) * 23574241182188703245000) * (23574241182188703245000 : Int) = (-20225652503300622283649 : Int) * 23574241182188703245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X - pinnedEdge 8) = N3.frac (-20225652503300622283649) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082P08U = N3.frac (-20225652503300622283649) (23574241182188703245000) := by simp only [q11EdgeS005G020082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-20225652503300622283649 : Int) * 23574241182188703245000 = (-20225652503300622283649 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X - pinnedEdge 8) = q11EdgeS005G020082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082P08LogArgument_exact : q11EdgeS005G020082P08U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082P08LogArgument := by
  have hBridge1 : q11EdgeS005G020082P08U = N3.frac (-20225652503300622283649) (23574241182188703245000) := by simp only [q11EdgeS005G020082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20225652503300622283649 : Int) * (-20225652503300622283649 : Int) * (555744847316001828742947680094673530025000000 : Int) = (409077019184270728696576319404320339812755201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P08U * q11EdgeS005G020082P08U) = N3.frac (409077019184270728696576319404320339812755201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08U ^ 2) = (q11EdgeS005G020082P08U * q11EdgeS005G020082P08U) := pow_two q11EdgeS005G020082P08U
  have hBridge8 : (q11EdgeS005G020082P08U ^ 2) = N3.frac (409077019184270728696576319404320339812755201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((409077019184270728696576319404320339812755201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (896102910101849622132098819404320339812755201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082P08U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (896102910101849622132098819404320339812755201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082P08LogArgument = N3.frac (896102910101849622132098819404320339812755201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (896102910101849622132098819404320339812755201 : Int) * 555744847316001828742947680094673530025000000 = (896102910101849622132098819404320339812755201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082P08U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082P08AtanArgument_exact : q11EdgeS005G020082P08U / q11EdgeS005G020082Y = q11EdgeS005G020082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G020082P08U = N3.frac (-20225652503300622283649) (23574241182188703245000) := by simp only [q11EdgeS005G020082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20225652503300622283649 : Int) * 4714848236437740649 * (22068663097650000000000 : Int) = (-20225652503300622283649 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P08U / q11EdgeS005G020082Y) = N3.frac (-20225652503300622283649) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082P08AtanArgument = N3.frac (-20225652503300622283649) (22068663097650000000000) := by simp only [q11EdgeS005G020082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-20225652503300622283649 : Int) * 22068663097650000000000 = (-20225652503300622283649 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P08U / q11EdgeS005G020082Y) = q11EdgeS005G020082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082P08LogK : Int := 1
def q11EdgeS005G020082P08LogDown : Rat := ((886445977951 : Rat) / 1099511627776)
def q11EdgeS005G020082P08LogUp : Rat := ((27701436811 : Rat) / 34359738368)
def q11EdgeS005G020082P08LogY : Rat := ((-213065649825 : Rat) / 1985957605727)
theorem q11EdgeS005G020082P08LogK_exact : logRed q11EdgeS005G020082P08LogArgument = q11EdgeS005G020082P08LogK := by
  have hBridge1 : q11EdgeS005G020082P08LogArgument = N3.frac (896102910101849622132098819404320339812755201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (210485876676672863075796280368903759406284801 : Int) * 896102910101849622132098819404320339812755201 + (-339394971516589081497164996180265467788338524 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082P08LogArgument.num = (896102910101849622132098819404320339812755201 : Int) ∧ q11EdgeS005G020082P08LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (210485876676672863075796280368903759406284801) (-339394971516589081497164996180265467788338524) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 896102910101849622132098819404320339812755201 := by decide +kernel
  have hInt6 : (896102910101849622132098819404320339812755201 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 896102910101849622132098819404320339812755201 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 555744847316001828742947680094673530025000000 := by decide +kernel
  have hInt9 : (555744847316001828742947680094673530025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 555744847316001828742947680094673530025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1111489694632003657485895360189347060050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (896102910101849622132098819404320339812755201 : Int) * 1 * (1111489694632003657485895360189347060050000000 : Int) = (896102910101849622132098819404320339812755201 : Int) * 555744847316001828742947680094673530025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P08LogArgument / pow2z (1 : Int)) = N3.frac (896102910101849622132098819404320339812755201) (1111489694632003657485895360189347060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1111489694632003657485895360189347060050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (896102910101849622132098819404320339812755201 : Int) * 3 ≤ (4 : Int) * 1111489694632003657485895360189347060050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1111489694632003657485895360189347060050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1111489694632003657485895360189347060050000000 ≤ (896102910101849622132098819404320339812755201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 148 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 896102910101849622132098819404320339812755201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G020082P08LogDown_exact : rdn (q11EdgeS005G020082P08LogArgument / pow2z q11EdgeS005G020082P08LogK) = q11EdgeS005G020082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P08LogArgument = N3.frac (896102910101849622132098819404320339812755201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1111489694632003657485895360189347060050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (896102910101849622132098819404320339812755201 : Int) * 1 * (1111489694632003657485895360189347060050000000 : Int) = (896102910101849622132098819404320339812755201 : Int) * 555744847316001828742947680094673530025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P08LogArgument / pow2z q11EdgeS005G020082P08LogK) = N3.frac (896102910101849622132098819404320339812755201) (1111489694632003657485895360189347060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1111489694632003657485895360189347060050000000 : Nat) := by decide +kernel
  have hInt17 : (886445977951 : Int) * 1111489694632003657485895360189347060050000000 ≤ (896102910101849622132098819404320339812755201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (896102910101849622132098819404320339812755201 : Int) * 1099511627776 < ((886445977951 : Int)+1) * 1111489694632003657485895360189347060050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082P08LogArgument / pow2z q11EdgeS005G020082P08LogK)) = N3.frac (886445977951) 1099511627776 := root129_rdn_cert (886445977951 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P08LogDown = N3.frac (886445977951) (1099511627776) := by simp only [q11EdgeS005G020082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (886445977951 : Int) * 1099511627776 = (886445977951 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082P08LogArgument / pow2z q11EdgeS005G020082P08LogK)) = q11EdgeS005G020082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P08LogUp_exact : rup (q11EdgeS005G020082P08LogArgument / pow2z q11EdgeS005G020082P08LogK) = q11EdgeS005G020082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P08LogArgument = N3.frac (896102910101849622132098819404320339812755201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1111489694632003657485895360189347060050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (896102910101849622132098819404320339812755201 : Int) * 1 * (1111489694632003657485895360189347060050000000 : Int) = (896102910101849622132098819404320339812755201 : Int) * 555744847316001828742947680094673530025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P08LogArgument / pow2z q11EdgeS005G020082P08LogK) = N3.frac (896102910101849622132098819404320339812755201) (1111489694632003657485895360189347060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1111489694632003657485895360189347060050000000 : Nat) := by decide +kernel
  have hInt17 : ((886445977952 : Int)-1) * 1111489694632003657485895360189347060050000000 < (896102910101849622132098819404320339812755201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (896102910101849622132098819404320339812755201 : Int) * 1099511627776 ≤ (886445977952 : Int) * 1111489694632003657485895360189347060050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082P08LogArgument / pow2z q11EdgeS005G020082P08LogK)) = N3.frac (886445977952) 1099511627776 := root129_rup_cert (886445977952 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P08LogUp = N3.frac (27701436811) (34359738368) := by simp only [q11EdgeS005G020082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (886445977952 : Int) * 34359738368 = (27701436811 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082P08LogArgument / pow2z q11EdgeS005G020082P08LogK)) = q11EdgeS005G020082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P08LogY_exact : logCoordinate q11EdgeS005G020082P08LogDown = q11EdgeS005G020082P08LogY := by
  have hBridge1 : q11EdgeS005G020082P08LogDown = N3.frac (886445977951) (1099511627776) := by simp only [q11EdgeS005G020082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((886445977951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-213065649825 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082P08LogDown - (1 : Rat)) = N3.frac (-213065649825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((886445977951 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1985957605727 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P08LogDown + (1 : Rat)) = N3.frac (1985957605727) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-213065649825 : Int) * 1099511627776 * (1985957605727 : Int) = (-213065649825 : Int) * 1099511627776 * (1985957605727 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082P08LogDown - (1 : Rat)) / (q11EdgeS005G020082P08LogDown + (1 : Rat))) = N3.frac (-213065649825) (1985957605727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082P08LogDown = ((q11EdgeS005G020082P08LogDown - (1 : Rat)) / (q11EdgeS005G020082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082P08LogDown = N3.frac (-213065649825) (1985957605727) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-213065649825 : Int) * 1985957605727 = (-213065649825 : Int) * 1985957605727 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082P08LogDown = q11EdgeS005G020082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082P08LogH0 : Rat := ((10538215533064432424772523452010132989885390525892417649838210336635926140977822268743851724668337868062323297031241537285764 : Rat) / 10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139)
def q11EdgeS005G020082P08LogH1 : Rat := ((2680193757130595433732144541370652568020581369437878266201095932372014708959640758088541314668042091 : Rat) / 7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273)
def q11EdgeS005G020082P08LogH2 : Rat := ((680456780746207237760328653215322263654092658490240518059610631509349791904 : Rat) / 3374290969849967540917077340048636077442616972392873093051487689833682443895)
def q11EdgeS005G020082P08LogH3 : Rat := ((172655163784615220847750655191381158758786348269751 : Rat) / 1197762242769886999136304999687257233911460337815757)
def q11EdgeS005G020082P08LogH4 : Rat := ((43792876469412247917959444 : Rat) / 390458733562746919936654371)
def q11EdgeS005G020082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P08LogP1 : Rat := ((45396971135349522530625 : Rat) / 3944027611744918383198529)
def q11EdgeS005G020082P08LogP2 : Rat := ((2060884988263757716692752723018164504062890625 : Rat) / 15555353802206324664107857138795548492356627763841)
def q11EdgeS005G020082P08LogP3 : Rat := ((93557936325484948567759425052658586808971304473089719000402587890625 : Rat) / 61350744906363046198492315273611565044411217679870419873663412542430589889)
def q11EdgeS005G020082P08LogP4 : Rat := ((4247246934850908781672070323643488963907362321353758251518979036647694520022705230712890625 : Rat) / 241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281)
def q11EdgeS005G020082P08LogP5 : Rat := ((192812146506128439986943357662584634163596419149452318034603501291290884092873855708496891840234303379058837890625 : Rat) / 954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649)
def q11EdgeS005G020082P08LogP6 : Rat := ((8753087449483496080071907649103855590948082574128148183548039863572894434142642531875923200684468638086912634097330045759677886962890625 : Rat) / 3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321)
theorem q11EdgeS005G020082P08LogH6_exact : hsum (q11EdgeS005G020082P08LogY ^ 2) 6 0 = q11EdgeS005G020082P08LogH6 := by
  have hBridge1 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge8 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082P08LogH5_exact : hsum (q11EdgeS005G020082P08LogY ^ 2) 5 1 = q11EdgeS005G020082P08LogH5 := by
  have hBridge1 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge8 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45396971135349522530625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3944027611744918383198529 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH6)) = q11EdgeS005G020082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 5 0 q11EdgeS005G020082P08LogH6 q11EdgeS005G020082P08LogH5 q11EdgeS005G020082P08LogH6_exact hBridge32
theorem q11EdgeS005G020082P08LogH4_exact : hsum (q11EdgeS005G020082P08LogY ^ 2) 4 2 = q11EdgeS005G020082P08LogH4 := by
  have hBridge1 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge8 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P08LogH4 = N3.frac (43792876469412247917959444) (390458733562746919936654371) := by simp only [q11EdgeS005G020082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43384303729194102215183819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45396971135349522530625 : Int) * (1 : Int) * (43384303729194102215183819 : Int) = (45396971135349522530625 : Int) * 3944027611744918383198529 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH5) = N3.frac (45396971135349522530625) (43384303729194102215183819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43384303729194102215183819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (390458733562746919936654371 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43384303729194102215183819 + (45396971135349522530625 : Int) * 9) * (390458733562746919936654371 : Int) = (43792876469412247917959444 : Int) * 9 * 43384303729194102215183819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH5)) = N3.frac (43792876469412247917959444) (390458733562746919936654371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390458733562746919936654371 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (390458733562746919936654371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43792876469412247917959444 : Int) * 390458733562746919936654371 = (43792876469412247917959444 : Int) * 390458733562746919936654371 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH5)) = q11EdgeS005G020082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 4 1 q11EdgeS005G020082P08LogH5 q11EdgeS005G020082P08LogH4 q11EdgeS005G020082P08LogH5_exact hBridge32
theorem q11EdgeS005G020082P08LogH3_exact : hsum (q11EdgeS005G020082P08LogY ^ 2) 3 3 = q11EdgeS005G020082P08LogH3 := by
  have hBridge1 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge8 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P08LogH3 = N3.frac (172655163784615220847750655191381158758786348269751) (1197762242769886999136304999687257233911460337815757) := by simp only [q11EdgeS005G020082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P08LogH4 = N3.frac (43792876469412247917959444) (390458733562746919936654371) := by simp only [q11EdgeS005G020082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (390458733562746919936654371 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (171108891824269571305186428526751033415922905402251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45396971135349522530625 : Int) * (43792876469412247917959444 : Int) * (171108891824269571305186428526751033415922905402251 : Int) = (220895994335092791794889523518589334694777552500 : Int) * 3944027611744918383198529 * 390458733562746919936654371 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH4) = N3.frac (220895994335092791794889523518589334694777552500) (171108891824269571305186428526751033415922905402251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (171108891824269571305186428526751033415922905402251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1197762242769886999136304999687257233911460337815757 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 171108891824269571305186428526751033415922905402251 + (220895994335092791794889523518589334694777552500 : Int) * 7) * (1197762242769886999136304999687257233911460337815757 : Int) = (172655163784615220847750655191381158758786348269751 : Int) * 7 * 171108891824269571305186428526751033415922905402251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH4)) = N3.frac (172655163784615220847750655191381158758786348269751) (1197762242769886999136304999687257233911460337815757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1197762242769886999136304999687257233911460337815757 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1197762242769886999136304999687257233911460337815757 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (172655163784615220847750655191381158758786348269751 : Int) * 1197762242769886999136304999687257233911460337815757 = (172655163784615220847750655191381158758786348269751 : Int) * 1197762242769886999136304999687257233911460337815757 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH4)) = q11EdgeS005G020082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 3 2 q11EdgeS005G020082P08LogH4 q11EdgeS005G020082P08LogH3 q11EdgeS005G020082P08LogH4_exact hBridge32
theorem q11EdgeS005G020082P08LogH2_exact : hsum (q11EdgeS005G020082P08LogY ^ 2) 2 4 = q11EdgeS005G020082P08LogH2 := by
  have hBridge1 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge8 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P08LogH2 = N3.frac (680456780746207237760328653215322263654092658490240518059610631509349791904) (3374290969849967540917077340048636077442616972392873093051487689833682443895) := by simp only [q11EdgeS005G020082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P08LogH3 = N3.frac (172655163784615220847750655191381158758786348269751) (1197762242769886999136304999687257233911460337815757) := by simp only [q11EdgeS005G020082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1197762242769886999136304999687257233911460337815757 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (674858193969993508183415468009727215488523394478574618610297537966736488779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45396971135349522530625 : Int) * (172655163784615220847750655191381158758786348269751 : Int) * (674858193969993508183415468009727215488523394478574618610297537966736488779 : Int) = (1119717355242745915382637041119009633113852802333179889862618708522660625 : Int) * 3944027611744918383198529 * 1197762242769886999136304999687257233911460337815757 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH3) = N3.frac (1119717355242745915382637041119009633113852802333179889862618708522660625) (674858193969993508183415468009727215488523394478574618610297537966736488779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (674858193969993508183415468009727215488523394478574618610297537966736488779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3374290969849967540917077340048636077442616972392873093051487689833682443895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 674858193969993508183415468009727215488523394478574618610297537966736488779 + (1119717355242745915382637041119009633113852802333179889862618708522660625 : Int) * 5) * (3374290969849967540917077340048636077442616972392873093051487689833682443895 : Int) = (680456780746207237760328653215322263654092658490240518059610631509349791904 : Int) * 5 * 674858193969993508183415468009727215488523394478574618610297537966736488779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH3)) = N3.frac (680456780746207237760328653215322263654092658490240518059610631509349791904) (3374290969849967540917077340048636077442616972392873093051487689833682443895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3374290969849967540917077340048636077442616972392873093051487689833682443895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3374290969849967540917077340048636077442616972392873093051487689833682443895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (680456780746207237760328653215322263654092658490240518059610631509349791904 : Int) * 3374290969849967540917077340048636077442616972392873093051487689833682443895 = (680456780746207237760328653215322263654092658490240518059610631509349791904 : Int) * 3374290969849967540917077340048636077442616972392873093051487689833682443895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH3)) = q11EdgeS005G020082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 2 3 q11EdgeS005G020082P08LogH3 q11EdgeS005G020082P08LogH2 q11EdgeS005G020082P08LogH3_exact hBridge32
theorem q11EdgeS005G020082P08LogH1_exact : hsum (q11EdgeS005G020082P08LogY ^ 2) 1 5 = q11EdgeS005G020082P08LogH1 := by
  have hBridge1 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge8 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P08LogH1 = N3.frac (2680193757130595433732144541370652568020581369437878266201095932372014708959640758088541314668042091) (7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273) := by simp only [q11EdgeS005G020082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P08LogH2 = N3.frac (680456780746207237760328653215322263654092658490240518059610631509349791904) (3374290969849967540917077340048636077442616972392873093051487689833682443895) := by simp only [q11EdgeS005G020082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3374290969849967540917077340048636077442616972392873093051487689833682443895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2661659351029962376506551895142007313498022636524249780159179932688591000894713889892348552737806091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45396971135349522530625 : Int) * (680456780746207237760328653215322263654092658490240518059610631509349791904 : Int) * (2661659351029962376506551895142007313498022636524249780159179932688591000894713889892348552737806091 : Int) = (6178135366877685741864215409548418174186244304542828680638666561141236021642289398730920643412000 : Int) * 3944027611744918383198529 * 3374290969849967540917077340048636077442616972392873093051487689833682443895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH2) = N3.frac (6178135366877685741864215409548418174186244304542828680638666561141236021642289398730920643412000) (2661659351029962376506551895142007313498022636524249780159179932688591000894713889892348552737806091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2661659351029962376506551895142007313498022636524249780159179932688591000894713889892348552737806091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2661659351029962376506551895142007313498022636524249780159179932688591000894713889892348552737806091 + (6178135366877685741864215409548418174186244304542828680638666561141236021642289398730920643412000 : Int) * 3) * (7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273 : Int) = (2680193757130595433732144541370652568020581369437878266201095932372014708959640758088541314668042091 : Int) * 3 * 2661659351029962376506551895142007313498022636524249780159179932688591000894713889892348552737806091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH2)) = N3.frac (2680193757130595433732144541370652568020581369437878266201095932372014708959640758088541314668042091) (7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2680193757130595433732144541370652568020581369437878266201095932372014708959640758088541314668042091 : Int) * 7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273 = (2680193757130595433732144541370652568020581369437878266201095932372014708959640758088541314668042091 : Int) * 7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH2)) = q11EdgeS005G020082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 1 4 q11EdgeS005G020082P08LogH2 q11EdgeS005G020082P08LogH1 q11EdgeS005G020082P08LogH2_exact hBridge32
theorem q11EdgeS005G020082P08LogH0_exact : hsum (q11EdgeS005G020082P08LogY ^ 2) 0 6 = q11EdgeS005G020082P08LogH0 := by
  have hBridge1 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge8 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P08LogH0 = N3.frac (10538215533064432424772523452010132989885390525892417649838210336635926140977822268743851724668337868062323297031241537285764) (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139) := by simp only [q11EdgeS005G020082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P08LogH1 = N3.frac (2680193757130595433732144541370652568020581369437878266201095932372014708959640758088541314668042091) (7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273) := by simp only [q11EdgeS005G020082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45396971135349522530625 : Int) * (2680193757130595433732144541370652568020581369437878266201095932372014708959640758088541314668042091 : Int) * (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 : Int) = (40557559543200543145019527806954152205017369001990779791234884464197186093289099271640108111666019770069893929486778845625 : Int) * 3944027611744918383198529 * 7984978053089887129519655685426021940494067909572749340477539798065773002684141669677045658213418273 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH1) = N3.frac (40557559543200543145019527806954152205017369001990779791234884464197186093289099271640108111666019770069893929486778845625) (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 + (40557559543200543145019527806954152205017369001990779791234884464197186093289099271640108111666019770069893929486778845625 : Int) * 1) * (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 : Int) = (10538215533064432424772523452010132989885390525892417649838210336635926140977822268743851724668337868062323297031241537285764 : Int) * 1 * 10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH1)) = N3.frac (10538215533064432424772523452010132989885390525892417649838210336635926140977822268743851724668337868062323297031241537285764) (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10538215533064432424772523452010132989885390525892417649838210336635926140977822268743851724668337868062323297031241537285764 : Int) * 10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 = (10538215533064432424772523452010132989885390525892417649838210336635926140977822268743851724668337868062323297031241537285764 : Int) * 10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P08LogY ^ 2) * q11EdgeS005G020082P08LogH1)) = q11EdgeS005G020082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 0 5 q11EdgeS005G020082P08LogH1 q11EdgeS005G020082P08LogH0 q11EdgeS005G020082P08LogH1_exact hBridge32
theorem q11EdgeS005G020082P08LogP0_exact : (q11EdgeS005G020082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P08LogP0 := by
  have hBridge1 : q11EdgeS005G020082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082P08LogP1_exact : (q11EdgeS005G020082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P08LogP1 := by
  have hBridge1 : q11EdgeS005G020082P08LogP1 = N3.frac (45396971135349522530625) (3944027611744918383198529) := by simp only [q11EdgeS005G020082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge10 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (45396971135349522530625 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1 * 3944027611744918383198529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P08LogP0 * (q11EdgeS005G020082P08LogY ^ 2)) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45396971135349522530625 : Int) * 3944027611744918383198529 = (45396971135349522530625 : Int) * 3944027611744918383198529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P08LogP0 * (q11EdgeS005G020082P08LogY ^ 2)) = q11EdgeS005G020082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 0 q11EdgeS005G020082P08LogP0 q11EdgeS005G020082P08LogP1 q11EdgeS005G020082P08LogP0_exact hBridge19
theorem q11EdgeS005G020082P08LogP2_exact : (q11EdgeS005G020082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P08LogP2 := by
  have hBridge1 : q11EdgeS005G020082P08LogP2 = N3.frac (2060884988263757716692752723018164504062890625) (15555353802206324664107857138795548492356627763841) := by simp only [q11EdgeS005G020082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P08LogP1 = N3.frac (45396971135349522530625) (3944027611744918383198529) := by simp only [q11EdgeS005G020082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge10 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge9.trans hBridge8
  have hInt11 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15555353802206324664107857138795548492356627763841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45396971135349522530625 : Int) * (45396971135349522530625 : Int) * (15555353802206324664107857138795548492356627763841 : Int) = (2060884988263757716692752723018164504062890625 : Int) * 3944027611744918383198529 * 3944027611744918383198529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P08LogP1 * (q11EdgeS005G020082P08LogY ^ 2)) = N3.frac (2060884988263757716692752723018164504062890625) (15555353802206324664107857138795548492356627763841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15555353802206324664107857138795548492356627763841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15555353802206324664107857138795548492356627763841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2060884988263757716692752723018164504062890625 : Int) * 15555353802206324664107857138795548492356627763841 = (2060884988263757716692752723018164504062890625 : Int) * 15555353802206324664107857138795548492356627763841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P08LogP1 * (q11EdgeS005G020082P08LogY ^ 2)) = q11EdgeS005G020082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 1 q11EdgeS005G020082P08LogP1 q11EdgeS005G020082P08LogP2 q11EdgeS005G020082P08LogP1_exact hBridge19
theorem q11EdgeS005G020082P08LogP3_exact : (q11EdgeS005G020082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P08LogP3 := by
  have hBridge1 : q11EdgeS005G020082P08LogP3 = N3.frac (93557936325484948567759425052658586808971304473089719000402587890625) (61350744906363046198492315273611565044411217679870419873663412542430589889) := by simp only [q11EdgeS005G020082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P08LogP2 = N3.frac (2060884988263757716692752723018164504062890625) (15555353802206324664107857138795548492356627763841) := by simp only [q11EdgeS005G020082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge10 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge9.trans hBridge8
  have hInt11 : (15555353802206324664107857138795548492356627763841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (61350744906363046198492315273611565044411217679870419873663412542430589889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2060884988263757716692752723018164504062890625 : Int) * (45396971135349522530625 : Int) * (61350744906363046198492315273611565044411217679870419873663412542430589889 : Int) = (93557936325484948567759425052658586808971304473089719000402587890625 : Int) * 15555353802206324664107857138795548492356627763841 * 3944027611744918383198529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P08LogP2 * (q11EdgeS005G020082P08LogY ^ 2)) = N3.frac (93557936325484948567759425052658586808971304473089719000402587890625) (61350744906363046198492315273611565044411217679870419873663412542430589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61350744906363046198492315273611565044411217679870419873663412542430589889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (61350744906363046198492315273611565044411217679870419873663412542430589889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (93557936325484948567759425052658586808971304473089719000402587890625 : Int) * 61350744906363046198492315273611565044411217679870419873663412542430589889 = (93557936325484948567759425052658586808971304473089719000402587890625 : Int) * 61350744906363046198492315273611565044411217679870419873663412542430589889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P08LogP2 * (q11EdgeS005G020082P08LogY ^ 2)) = q11EdgeS005G020082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 2 q11EdgeS005G020082P08LogP2 q11EdgeS005G020082P08LogP3 q11EdgeS005G020082P08LogP2_exact hBridge19
theorem q11EdgeS005G020082P08LogP4_exact : (q11EdgeS005G020082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P08LogP4 := by
  have hBridge1 : q11EdgeS005G020082P08LogP4 = N3.frac (4247246934850908781672070323643488963907362321353758251518979036647694520022705230712890625) (241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281) := by simp only [q11EdgeS005G020082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P08LogP3 = N3.frac (93557936325484948567759425052658586808971304473089719000402587890625) (61350744906363046198492315273611565044411217679870419873663412542430589889) := by simp only [q11EdgeS005G020082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge10 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge9.trans hBridge8
  have hInt11 : (61350744906363046198492315273611565044411217679870419873663412542430589889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (93557936325484948567759425052658586808971304473089719000402587890625 : Int) * (45396971135349522530625 : Int) * (241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281 : Int) = (4247246934850908781672070323643488963907362321353758251518979036647694520022705230712890625 : Int) * 61350744906363046198492315273611565044411217679870419873663412542430589889 * 3944027611744918383198529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P08LogP3 * (q11EdgeS005G020082P08LogY ^ 2)) = N3.frac (4247246934850908781672070323643488963907362321353758251518979036647694520022705230712890625) (241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4247246934850908781672070323643488963907362321353758251518979036647694520022705230712890625 : Int) * 241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281 = (4247246934850908781672070323643488963907362321353758251518979036647694520022705230712890625 : Int) * 241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P08LogP3 * (q11EdgeS005G020082P08LogY ^ 2)) = q11EdgeS005G020082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 3 q11EdgeS005G020082P08LogP3 q11EdgeS005G020082P08LogP4 q11EdgeS005G020082P08LogP3_exact hBridge19
theorem q11EdgeS005G020082P08LogP5_exact : (q11EdgeS005G020082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P08LogP5 := by
  have hBridge1 : q11EdgeS005G020082P08LogP5 = N3.frac (192812146506128439986943357662584634163596419149452318034603501291290884092873855708496891840234303379058837890625) (954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649) := by simp only [q11EdgeS005G020082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P08LogP4 = N3.frac (4247246934850908781672070323643488963907362321353758251518979036647694520022705230712890625) (241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281) := by simp only [q11EdgeS005G020082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge10 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge9.trans hBridge8
  have hInt11 : (241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4247246934850908781672070323643488963907362321353758251518979036647694520022705230712890625 : Int) * (45396971135349522530625 : Int) * (954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649 : Int) = (192812146506128439986943357662584634163596419149452318034603501291290884092873855708496891840234303379058837890625 : Int) * 241969031911814761500595626831091573954365694229477252741743630244417363717701262717486232067073281 * 3944027611744918383198529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P08LogP4 * (q11EdgeS005G020082P08LogY ^ 2)) = N3.frac (192812146506128439986943357662584634163596419149452318034603501291290884092873855708496891840234303379058837890625) (954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (192812146506128439986943357662584634163596419149452318034603501291290884092873855708496891840234303379058837890625 : Int) * 954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649 = (192812146506128439986943357662584634163596419149452318034603501291290884092873855708496891840234303379058837890625 : Int) * 954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P08LogP4 * (q11EdgeS005G020082P08LogY ^ 2)) = q11EdgeS005G020082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 4 q11EdgeS005G020082P08LogP4 q11EdgeS005G020082P08LogP5 q11EdgeS005G020082P08LogP4_exact hBridge19
theorem q11EdgeS005G020082P08LogP6_exact : (q11EdgeS005G020082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P08LogP6 := by
  have hBridge1 : q11EdgeS005G020082P08LogP6 = N3.frac (8753087449483496080071907649103855590948082574128148183548039863572894434142642531875923200684468638086912634097330045759677886962890625) (3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321) := by simp only [q11EdgeS005G020082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P08LogP5 = N3.frac (192812146506128439986943357662584634163596419149452318034603501291290884092873855708496891840234303379058837890625) (954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649) := by simp only [q11EdgeS005G020082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge10 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge9.trans hBridge8
  have hInt11 : (954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (192812146506128439986943357662584634163596419149452318034603501291290884092873855708496891840234303379058837890625 : Int) * (45396971135349522530625 : Int) * (3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321 : Int) = (8753087449483496080071907649103855590948082574128148183548039863572894434142642531875923200684468638086912634097330045759677886962890625 : Int) * 954332543047384716511591265836652621607306650626402442731543222924702632262230288133837419686970168026568491191068614403649 * 3944027611744918383198529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P08LogP5 * (q11EdgeS005G020082P08LogY ^ 2)) = N3.frac (8753087449483496080071907649103855590948082574128148183548039863572894434142642531875923200684468638086912634097330045759677886962890625) (3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8753087449483496080071907649103855590948082574128148183548039863572894434142642531875923200684468638086912634097330045759677886962890625 : Int) * 3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321 = (8753087449483496080071907649103855590948082574128148183548039863572894434142642531875923200684468638086912634097330045759677886962890625 : Int) * 3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P08LogP5 * (q11EdgeS005G020082P08LogY ^ 2)) = q11EdgeS005G020082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08LogY ^ 2) 5 q11EdgeS005G020082P08LogP5 q11EdgeS005G020082P08LogP6 q11EdgeS005G020082P08LogP5_exact hBridge19
def q11EdgeS005G020082P08LogPositive : QI := ⟨((525287260339 : Rat) / 1099511627776), ((525287260343 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082P08LogPositive_exact : logPos q11EdgeS005G020082P08LogArgument q11EdgeS005G020082P08LogK = q11EdgeS005G020082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082P08LogArgument q11EdgeS005G020082P08LogK q11EdgeS005G020082P08LogDown q11EdgeS005G020082P08LogUp q11EdgeS005G020082P08LogY q11EdgeS005G020082P08LogH0 q11EdgeS005G020082P08LogP6 q11EdgeS005G020082P08LogPositive
    q11EdgeS005G020082P08LogDown_exact q11EdgeS005G020082P08LogUp_exact q11EdgeS005G020082P08LogY_exact q11EdgeS005G020082P08LogH0_exact q11EdgeS005G020082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P08LogDown = N3.frac (886445977951) (1099511627776) := by simp only [q11EdgeS005G020082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P08LogUp = N3.frac (27701436811) (34359738368) := by simp only [q11EdgeS005G020082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P08LogY = N3.frac (-213065649825) (1985957605727) := by simp only [q11EdgeS005G020082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082P08LogH0 = N3.frac (10538215533064432424772523452010132989885390525892417649838210336635926140977822268743851724668337868062323297031241537285764) (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139) := by simp only [q11EdgeS005G020082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P08LogP6 = N3.frac (8753087449483496080071907649103855590948082574128148183548039863572894434142642531875923200684468638086912634097330045759677886962890625) (3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321) := by simp only [q11EdgeS005G020082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (886445977951 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1985957605727 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-213065649825 : Int) * 1 < (0 : Int) * 1985957605727 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G020082P08LogY) = N3.frac (213065649825) (1985957605727) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-213065649825) (1985957605727))
  have hInt18 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-213065649825 : Int) * (10538215533064432424772523452010132989885390525892417649838210336635926140977822268743851724668337868062323297031241537285764 : Int) * (20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053 : Int) = (-2245331740548282068178958137107591187974600884673166454603077591490365607668144262603264554189906390461354026881197971468323273381591300 : Int) * 1985957605727 * 10497657973521231881627503924203178837680373156890426870046975452171728954884533169472211616556671848292253403101754758440139 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogH0) = N3.frac (-2245331740548282068178958137107591187974600884673166454603077591490365607668144262603264554189906390461354026881197971468323273381591300) (20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2245331740548282068178958137107591187974600884673166454603077591490365607668144262603264554189906390461354026881197971468323273381591300 : Int) * (20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053 : Int) = (-4490663481096564136357916274215182375949201769346332909206155182980731215336288525206529108379812780922708053762395942936646546763182600 : Int) * 1 * 20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogH0)) = N3.frac (-4490663481096564136357916274215182375949201769346332909206155182980731215336288525206529108379812780922708053762395942936646546763182600) (20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7474973438129894604681799721381292286344381682799337633817609727753201647671473383065654011326196329338264588543161097869557028581530134305625233728906817702367 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (213065649825 : Int) * (8753087449483496080071907649103855590948082574128148183548039863572894434142642531875923200684468638086912634097330045759677886962890625 : Int) * (7474973438129894604681799721381292286344381682799337633817609727753201647671473383065654011326196329338264588543161097869557028581530134305625233728906817702367 : Int) = (1864982265399252952913361235983701070398312601494372625551556487637163098866727797796826853025630195158820785211950078497282754768431186676025390625 : Int) * 1985957605727 * 3763913900565631258261721954847581162323044744850172219215895358643995686875344208924982953721075894761128303668809093788451147423827383328509032321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) = N3.frac (1864982265399252952913361235983701070398312601494372625551556487637163098866727797796826853025630195158820785211950078497282754768431186676025390625) (7474973438129894604681799721381292286344381682799337633817609727753201647671473383065654011326196329338264588543161097869557028581530134305625233728906817702367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1985957605727 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-213065649825 : Int) * (-213065649825 : Int) * (3944027611744918383198529 : Int) = (45396971135349522530625 : Int) * 1985957605727 * 1985957605727 := by decide +kernel
  have hBridge37 : (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) = N3.frac (45396971135349522530625) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G020082P08LogY ^ 2) = (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogY) := pow_two q11EdgeS005G020082P08LogY
  have hBridge39 : (q11EdgeS005G020082P08LogY ^ 2) = N3.frac (45396971135349522530625) (3944027611744918383198529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3944027611744918383198529 - (45396971135349522530625 : Int) * 1) * (3944027611744918383198529 : Int) = (3898630640609568860667904 : Int) * 1 * 3944027611744918383198529 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2)) = N3.frac (3898630640609568860667904) (3944027611744918383198529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7474973438129894604681799721381292286344381682799337633817609727753201647671473383065654011326196329338264588543161097869557028581530134305625233728906817702367 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3944027611744918383198529 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7388934194287441953310886716232199035381762736595061554244405886017441047688663083069752523872115585953378425986832612399864612249293431260749518597171804372992 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3898630640609568860667904 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1864982265399252952913361235983701070398312601494372625551556487637163098866727797796826853025630195158820785211950078497282754768431186676025390625 : Int) * 3944027611744918383198529 * (7388934194287441953310886716232199035381762736595061554244405886017441047688663083069752523872115585953378425986832612399864612249293431260749518597171804372992 : Int) = (1864982265399252952913361235983701070398312601494372625551556487637163098866727797796826853025630195158820785211950078497282754768431186676025390625 : Int) * 7474973438129894604681799721381292286344381682799337633817609727753201647671473383065654011326196329338264588543161097869557028581530134305625233728906817702367 * (3898630640609568860667904 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) / ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2))) = N3.frac (1864982265399252952913361235983701070398312601494372625551556487637163098866727797796826853025630195158820785211950078497282754768431186676025390625) (7388934194287441953310886716232199035381762736595061554244405886017441047688663083069752523872115585953378425986832612399864612249293431260749518597171804372992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7388934194287441953310886716232199035381762736595061554244405886017441047688663083069752523872115585953378425986832612399864612249293431260749518597171804372992 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3694467097143720976655443358116099517690881368297530777122202943008720523844331541534876261936057792976689212993416306199932306124646715630374759298585902186496 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1864982265399252952913361235983701070398312601494372625551556487637163098866727797796826853025630195158820785211950078497282754768431186676025390625 : Int) * (3694467097143720976655443358116099517690881368297530777122202943008720523844331541534876261936057792976689212993416306199932306124646715630374759298585902186496 : Int) = (1864982265399252952913361235983701070398312601494372625551556487637163098866727797796826853025630195158820785211950078497282754768431186676025390625 : Int) * 1 * 7388934194287441953310886716232199035381762736595061554244405886017441047688663083069752523872115585953378425986832612399864612249293431260749518597171804372992 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) / ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2)))) = N3.frac (1864982265399252952913361235983701070398312601494372625551556487637163098866727797796826853025630195158820785211950078497282754768431186676025390625) (3694467097143720976655443358116099517690881368297530777122202943008720523844331541534876261936057792976689212993416306199932306124646715630374759298585902186496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G020082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G020082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G020082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G020082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((27701436811 : Int) * 1099511627776 - (886445977951 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G020082P08LogUp - q11EdgeS005G020082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (886445977951 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (886445977951 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (886445977951 : Int) = (1 : Int) * 1099511627776 * (886445977951 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P08LogUp - q11EdgeS005G020082P08LogDown) / q11EdgeS005G020082P08LogDown) = N3.frac (1) (886445977951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3694467097143720976655443358116099517690881368297530777122202943008720523844331541534876261936057792976689212993416306199932306124646715630374759298585902186496 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-4490663481096564136357916274215182375949201769346332909206155182980731215336288525206529108379812780922708053762395942936646546763182600 : Int) * 3694467097143720976655443358116099517690881368297530777122202943008720523844331541534876261936057792976689212993416306199932306124646715630374759298585902186496 - (1864982265399252952913361235983701070398312601494372625551556487637163098866727797796826853025630195158820785211950078497282754768431186676025390625 : Int) * 20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053) * (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 : Int) = (-8753719122055261986191945105184472529716996175938726319390366812962196071852796768329086468061071360113440747975066766146663756766356358242148684365012634932075 : Int) * 20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053 * 3694467097143720976655443358116099517690881368297530777122202943008720523844331541534876261936057792976689212993416306199932306124646715630374759298585902186496 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) / ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2))))) = N3.frac (-8753719122055261986191945105184472529716996175938726319390366812962196071852796768329086468061071360113440747975066766146663756766356358242148684365012634932075) (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G020082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8753719122055261986191945105184472529716996175938726319390366812962196071852796768329086468061071360113440747975066766146663756766356358242148684365012634932075 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456) * (19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000 : Int) = (9257881570133186102147587907092561345563769048108783958162567513634895824883834078720382440413052590392146562055868099385797306621528936547987810508732783713224072975238607001 : Int) * 40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) / ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2))))) + ((q11EdgeS005G020082P08LogK : Rat) * L2.lo)) = N3.frac (9257881570133186102147587907092561345563769048108783958162567513634895824883834078720382440413052590392146562055868099385797306621528936547987810508732783713224072975238607001) (19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3694467097143720976655443358116099517690881368297530777122202943008720523844331541534876261936057792976689212993416306199932306124646715630374759298585902186496 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-4490663481096564136357916274215182375949201769346332909206155182980731215336288525206529108379812780922708053762395942936646546763182600 : Int) * 3694467097143720976655443358116099517690881368297530777122202943008720523844331541534876261936057792976689212993416306199932306124646715630374759298585902186496 + (1864982265399252952913361235983701070398312601494372625551556487637163098866727797796826853025630195158820785211950078497282754768431186676025390625 : Int) * 20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053) * (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 : Int) = (-8753719122014232376353161540220378582525354752389963442157490615200061829124779180154018456509541169346876883681572708872000855039416137637243198258140076338325 : Int) * 20847903694835176431036536773381841930762108645158032679325477941012910037680487494989148110276364215842107342185528675424107693693076053 * 3694467097143720976655443358116099517690881368297530777122202943008720523844331541534876261936057792976689212993416306199932306124646715630374759298585902186496 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) / ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2))))) = N3.frac (-8753719122014232376353161540220378582525354752389963442157490615200061829124779180154018456509541169346876883681572708872000855039416137637243198258140076338325) (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (886445977951 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-8753719122014232376353161540220378582525354752389963442157490615200061829124779180154018456509541169346876883681572708872000855039416137637243198258140076338325 : Int) * 886445977951 + (1 : Int) * 40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456) * (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 : Int) = (-8753719121968387351298710521016952317016093248690576688628170874216047911379514608902497011907523707582505844537213522371183791704802766002353599738190885842069 : Int) * 40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 * 886445977951 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) / ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2))))) + ((q11EdgeS005G020082P08LogUp - q11EdgeS005G020082P08LogDown) / q11EdgeS005G020082P08LogDown)) = N3.frac (-8753719121968387351298710521016952317016093248690576688628170874216047911379514608902497011907523707582505844537213522371183791704802766002353599738190885842069) (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G020082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8753719121968387351298710521016952317016093248690576688628170874216047911379514608902497011907523707582505844537213522371183791704802766002353599738190885842069 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456) * (19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000 : Int) = (9257881570174611156189390180955448319633418174251012430613203249050078414901928328350206784054255182997650856603497398310350007810799514745464359654523295303199488373018283879 : Int) * 40639138068580930743209876939277094694599695051272838548344232373095925762287646956883638881296635722743581342927579368199255367371113871934122352284444924051456 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) / ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2))))) + ((q11EdgeS005G020082P08LogUp - q11EdgeS005G020082P08LogDown) / q11EdgeS005G020082P08LogDown)) + ((q11EdgeS005G020082P08LogK : Rat) * L2.hi)) = N3.frac (9257881570174611156189390180955448319633418174251012430613203249050078414901928328350206784054255182997650856603497398310350007810799514745464359654523295303199488373018283879) (19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (525287260339 : Int) * 19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000 ≤ (9257881570133186102147587907092561345563769048108783958162567513634895824883834078720382440413052590392146562055868099385797306621528936547987810508732783713224072975238607001 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (9257881570133186102147587907092561345563769048108783958162567513634895824883834078720382440413052590392146562055868099385797306621528936547987810508732783713224072975238607001 : Int) * 1099511627776 < ((525287260339 : Int)+1) * 19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) / ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2))))) + ((q11EdgeS005G020082P08LogK : Rat) * L2.lo))) = N3.frac (525287260339) 1099511627776 := root129_rdn_cert (525287260339 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((525287260343 : Int)-1) * 19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000 < (9257881570174611156189390180955448319633418174251012430613203249050078414901928328350206784054255182997650856603497398310350007810799514745464359654523295303199488373018283879 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (9257881570174611156189390180955448319633418174251012430613203249050078414901928328350206784054255182997650856603497398310350007810799514745464359654523295303199488373018283879 : Int) * 1099511627776 ≤ (525287260343 : Int) * 19378251108446565028767527074469134661960456395756167673275104700611079102653335073892421188972776280757704421485700306033733066258961616484700370924208128000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) / ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2))))) + ((q11EdgeS005G020082P08LogUp - q11EdgeS005G020082P08LogDown) / q11EdgeS005G020082P08LogDown)) + ((q11EdgeS005G020082P08LogK : Rat) * L2.hi))) = N3.frac (525287260343) 1099511627776 := root129_rup_cert (525287260343 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G020082P08LogPositive.lo = N3.frac (525287260339) (1099511627776) := by simp only [q11EdgeS005G020082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G020082P08LogPositive.hi = N3.frac (525287260343) (1099511627776) := by simp only [q11EdgeS005G020082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (525287260339 : Int) * 1099511627776 = (525287260339 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) / ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2))))) + ((q11EdgeS005G020082P08LogK : Rat) * L2.lo))) = q11EdgeS005G020082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (525287260343 : Int) * 1099511627776 = (525287260343 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G020082P08LogY * q11EdgeS005G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P08LogY) * q11EdgeS005G020082P08LogP6) / ((1 : Rat) - (q11EdgeS005G020082P08LogY ^ 2))))) + ((q11EdgeS005G020082P08LogUp - q11EdgeS005G020082P08LogDown) / q11EdgeS005G020082P08LogDown)) + ((q11EdgeS005G020082P08LogK : Rat) * L2.hi))) = q11EdgeS005G020082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G020082P08LogValue : QI := ⟨((525287260339 : Rat) / 1099511627776), ((525287260343 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082P08LogValue_exact : logI q11EdgeS005G020082P08LogArgument = q11EdgeS005G020082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082P08LogArgument q11EdgeS005G020082P08LogK q11EdgeS005G020082P08LogPositive q11EdgeS005G020082P08LogValue q11EdgeS005G020082P08LogK_exact q11EdgeS005G020082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P08LogArgument = N3.frac (896102910101849622132098819404320339812755201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (896102910101849622132098819404320339812755201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P08LogPositive.lo = N3.frac (525287260339) (1099511627776) := by simp only [q11EdgeS005G020082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082P08LogPositive.hi = N3.frac (525287260343) (1099511627776) := by simp only [q11EdgeS005G020082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082P08LogValue.lo = N3.frac (525287260339) (1099511627776) := by simp only [q11EdgeS005G020082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082P08LogValue.hi = N3.frac (525287260343) (1099511627776) := by simp only [q11EdgeS005G020082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (525287260339 : Int) * 1099511627776 = (525287260339 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P08LogPositive.lo = q11EdgeS005G020082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (525287260343 : Int) * 1099511627776 = (525287260343 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082P08LogPositive.hi = q11EdgeS005G020082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082P08AtanMagnitude : Rat := ((20225652503300622283649 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082P08AtanReduced : Rat := ((20225652503300622283649 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082P08AtanRatio : Rat := ((14696620720252489134596 : Rat) / 148951609900501866850947)
def q11EdgeS005G020082P08AtanDown : Rat := ((108485604027 : Rat) / 1099511627776)
def q11EdgeS005G020082P08AtanUp : Rat := ((27121401007 : Rat) / 274877906944)
def q11EdgeS005G020082P08AtanIndex : Nat := 3
theorem q11EdgeS005G020082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082P08AtanArgument = q11EdgeS005G020082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082P08AtanArgument = N3.frac (-20225652503300622283649) (22068663097650000000000) := by simp only [q11EdgeS005G020082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-20225652503300622283649 : Int) * 1 < (0 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G020082P08AtanArgument) = N3.frac (20225652503300622283649) (22068663097650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-20225652503300622283649) (22068663097650000000000))
  have hBridge8 : q11EdgeS005G020082P08AtanMagnitude = N3.frac (20225652503300622283649) (22068663097650000000000) := by simp only [q11EdgeS005G020082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (20225652503300622283649 : Int) * 22068663097650000000000 = (20225652503300622283649 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G020082P08AtanArgument) = q11EdgeS005G020082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G020082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082P08AtanMagnitude = q11EdgeS005G020082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G020082P08AtanMagnitude = N3.frac (20225652503300622283649) (22068663097650000000000) := by simp only [q11EdgeS005G020082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (20225652503300622283649 : Int) * 1 ≤ (1 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082P08AtanReduced = N3.frac (20225652503300622283649) (22068663097650000000000) := by simp only [q11EdgeS005G020082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (20225652503300622283649 : Int) * 22068663097650000000000 = (20225652503300622283649 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P08AtanMagnitude = q11EdgeS005G020082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082P08AtanIndex_exact : atIdx q11EdgeS005G020082P08AtanReduced = q11EdgeS005G020082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G020082P08AtanReduced = N3.frac (20225652503300622283649) (22068663097650000000000) := by simp only [q11EdgeS005G020082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 22068663097650000000000 ≤ (20225652503300622283649 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 22068663097650000000000 ≤ (20225652503300622283649 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 22068663097650000000000 ≤ (20225652503300622283649 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G020082P08AtanIndex]
theorem q11EdgeS005G020082P08AtanRatio_exact : (q11EdgeS005G020082P08AtanReduced - (q11EdgeS005G020082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082P08AtanReduced * ((q11EdgeS005G020082P08AtanIndex : Rat) / 4)) = q11EdgeS005G020082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G020082P08AtanReduced = N3.frac (20225652503300622283649) (22068663097650000000000) := by simp only [q11EdgeS005G020082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G020082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G020082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G020082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((20225652503300622283649 : Int) * 4 - (3 : Int) * 22068663097650000000000) * (22068663097650000000000 : Int) = (3674155180063122283649 : Int) * 22068663097650000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082P08AtanReduced - ((q11EdgeS005G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3674155180063122283649) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20225652503300622283649 : Int) * (3 : Int) * (29424884130200000000000 : Int) = (20225652503300622283649 : Int) * 22068663097650000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P08AtanReduced * ((q11EdgeS005G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (20225652503300622283649) (29424884130200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 29424884130200000000000 + (20225652503300622283649 : Int) * 1) * (29424884130200000000000 : Int) = (49650536633500622283649 : Int) * 1 * 29424884130200000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082P08AtanReduced * ((q11EdgeS005G020082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (49650536633500622283649) (29424884130200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (148951609900501866850947 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49650536633500622283649 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3674155180063122283649 : Int) * 29424884130200000000000 * (148951609900501866850947 : Int) = (14696620720252489134596 : Int) * 22068663097650000000000 * (49650536633500622283649 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082P08AtanReduced - ((q11EdgeS005G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P08AtanReduced * ((q11EdgeS005G020082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14696620720252489134596) (148951609900501866850947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082P08AtanRatio = N3.frac (14696620720252489134596) (148951609900501866850947) := by simp only [q11EdgeS005G020082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (148951609900501866850947 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (148951609900501866850947 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (14696620720252489134596 : Int) * 148951609900501866850947 = (14696620720252489134596 : Int) * 148951609900501866850947 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082P08AtanReduced - ((q11EdgeS005G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P08AtanReduced * ((q11EdgeS005G020082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082P08AtanDown_exact : rdn q11EdgeS005G020082P08AtanRatio = q11EdgeS005G020082P08AtanDown := by
  have hBridge1 : q11EdgeS005G020082P08AtanRatio = N3.frac (14696620720252489134596) (148951609900501866850947) := by simp only [q11EdgeS005G020082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (148951609900501866850947 : Nat) := by decide +kernel
  have hInt3 : (108485604027 : Int) * 148951609900501866850947 ≤ (14696620720252489134596 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (14696620720252489134596 : Int) * 1099511627776 < ((108485604027 : Int)+1) * 148951609900501866850947 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082P08AtanRatio) = N3.frac (108485604027) 1099511627776 := root129_rdn_cert (108485604027 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108485604027 : Int) * 1099511627776 = (108485604027 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082P08AtanRatio) = q11EdgeS005G020082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082P08AtanUp_exact : rup q11EdgeS005G020082P08AtanRatio = q11EdgeS005G020082P08AtanUp := by
  have hBridge1 : q11EdgeS005G020082P08AtanRatio = N3.frac (14696620720252489134596) (148951609900501866850947) := by simp only [q11EdgeS005G020082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (148951609900501866850947 : Nat) := by decide +kernel
  have hInt3 : ((108485604028 : Int)-1) * 148951609900501866850947 < (14696620720252489134596 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (14696620720252489134596 : Int) * 1099511627776 ≤ (108485604028 : Int) * 148951609900501866850947 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082P08AtanRatio) = N3.frac (108485604028) 1099511627776 := root129_rup_cert (108485604028 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P08AtanUp = N3.frac (27121401007) (274877906944) := by simp only [q11EdgeS005G020082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108485604028 : Int) * 274877906944 = (27121401007 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082P08AtanRatio) = q11EdgeS005G020082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082P08AtanH0 : Rat := ((990958783913374455106725906713112838237417276136631870008503356755080311610677182206755208020836421966458208211603254707317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G020082P08AtanH1 : Rat := ((817584688993092208371068087713834043485360543224147168071824549506524673997564806570193196796611401 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G020082P08AtanH2 : Rat := ((135108297266370633335843096958384480375344066453755066130836745604526393157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G020082P08AtanH3 : Rat := ((15955759147092114463716379206294625644389557721111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G020082P08AtanH4 : Rat := ((13192261879230993574217375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G020082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P08AtanP1 : Rat := ((11769126281103038616729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082P08AtanP2 : Rat := ((138512333420550239945216937266235425758659441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082P08AtanP3 : Rat := ((1630169143516704573655668190372383837185198059469297565194036388489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082P08AtanP4 : Rat := ((19185666509605678933906084661701361539922116611876110848176056025199096985358997418432481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082P08AtanP5 : Rat := ((225798531938678599426055833726433066653318085526747309105419568516415422333351769657276171020602725849723574649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082P08AtanP6 : Rat := ((2657451436473986153307865598420105455564483084816610836969338601419170345674264138938058247101276104330116320018213578627854131703121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082P08AtanH6_exact : hsum (-q11EdgeS005G020082P08AtanDown ^ 2) 6 0 = q11EdgeS005G020082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge8 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (-11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082P08AtanH5_exact : hsum (-q11EdgeS005G020082P08AtanDown ^ 2) 5 1 = q11EdgeS005G020082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge8 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (-11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-11769126281103038616729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH6)) = q11EdgeS005G020082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P08AtanDown ^ 2) 5 0 q11EdgeS005G020082P08AtanH6 q11EdgeS005G020082P08AtanH5 q11EdgeS005G020082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_723c7d987e337aa5 : q11EdgeS005G020082P08AtanH4 = N3.frac (13192261879230993574217375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanH4_exact : hsum (-q11EdgeS005G020082P08AtanDown ^ 2) 4 2 = q11EdgeS005G020082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge8 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (-11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P08AtanH4 = N3.frac (13192261879230993574217375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_723c7d987e337aa5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11769126281103038616729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11769126281103038616729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH5) = N3.frac (-11769126281103038616729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11769126281103038616729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13192261879230993574217375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH5)) = N3.frac (13192261879230993574217375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13192261879230993574217375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13192261879230993574217375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH5)) = q11EdgeS005G020082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P08AtanDown ^ 2) 4 1 q11EdgeS005G020082P08AtanH5 q11EdgeS005G020082P08AtanH4 q11EdgeS005G020082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_03acaf34d66e626a : q11EdgeS005G020082P08AtanH3 = N3.frac (15955759147092114463716379206294625644389557721111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanH3_exact : hsum (-q11EdgeS005G020082P08AtanDown ^ 2) 3 3 = q11EdgeS005G020082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge8 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (-11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P08AtanH3 = N3.frac (15955759147092114463716379206294625644389557721111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03acaf34d66e626a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P08AtanH4 = N3.frac (13192261879230993574217375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_723c7d987e337aa5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11769126281103038616729 : Int) * (13192261879230993574217375 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-17251266221116805217736279083498224546528607375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH4) = N3.frac (-17251266221116805217736279083498224546528607375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-17251266221116805217736279083498224546528607375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15955759147092114463716379206294625644389557721111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH4)) = N3.frac (15955759147092114463716379206294625644389557721111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15955759147092114463716379206294625644389557721111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15955759147092114463716379206294625644389557721111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH4)) = q11EdgeS005G020082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P08AtanDown ^ 2) 3 2 q11EdgeS005G020082P08AtanH4 q11EdgeS005G020082P08AtanH3 q11EdgeS005G020082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6f35588668fb74b8 : q11EdgeS005G020082P08AtanH2 = N3.frac (135108297266370633335843096958384480375344066453755066130836745604526393157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanH2_exact : hsum (-q11EdgeS005G020082P08AtanDown ^ 2) 2 4 = q11EdgeS005G020082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge8 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (-11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P08AtanH2 = N3.frac (135108297266370633335843096958384480375344066453755066130836745604526393157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f35588668fb74b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P08AtanH3 = N3.frac (15955759147092114463716379206294625644389557721111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03acaf34d66e626a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11769126281103038616729 : Int) * (15955759147092114463716379206294625644389557721111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-187785344312992008414162119764049068674438721133518728905386379001065919 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH3) = N3.frac (-187785344312992008414162119764049068674438721133518728905386379001065919) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-187785344312992008414162119764049068674438721133518728905386379001065919 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135108297266370633335843096958384480375344066453755066130836745604526393157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH3)) = N3.frac (135108297266370633335843096958384480375344066453755066130836745604526393157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135108297266370633335843096958384480375344066453755066130836745604526393157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135108297266370633335843096958384480375344066453755066130836745604526393157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH3)) = q11EdgeS005G020082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P08AtanDown ^ 2) 2 3 q11EdgeS005G020082P08AtanH3 q11EdgeS005G020082P08AtanH2 q11EdgeS005G020082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_525936423f3de69a : q11EdgeS005G020082P08AtanH1 = N3.frac (817584688993092208371068087713834043485360543224147168071824549506524673997564806570193196796611401) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanH1_exact : hsum (-q11EdgeS005G020082P08AtanDown ^ 2) 1 5 = q11EdgeS005G020082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge8 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (-11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P08AtanH1 = N3.frac (817584688993092208371068087713834043485360543224147168071824549506524673997564806570193196796611401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_525936423f3de69a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P08AtanH2 = N3.frac (135108297266370633335843096958384480375344066453755066130836745604526393157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f35588668fb74b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11769126281103038616729 : Int) * (135108297266370633335843096958384480375344066453755066130836745604526393157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1590106612152724450338423053814506878893565961054716119262156501676640142660601729549068891323453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH2) = N3.frac (-1590106612152724450338423053814506878893565961054716119262156501676640142660601729549068891323453) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1590106612152724450338423053814506878893565961054716119262156501676640142660601729549068891323453 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817584688993092208371068087713834043485360543224147168071824549506524673997564806570193196796611401 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH2)) = N3.frac (817584688993092208371068087713834043485360543224147168071824549506524673997564806570193196796611401) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817584688993092208371068087713834043485360543224147168071824549506524673997564806570193196796611401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817584688993092208371068087713834043485360543224147168071824549506524673997564806570193196796611401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH2)) = q11EdgeS005G020082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P08AtanDown ^ 2) 1 4 q11EdgeS005G020082P08AtanH2 q11EdgeS005G020082P08AtanH1 q11EdgeS005G020082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_68bc3a38198d484f : q11EdgeS005G020082P08AtanH0 = N3.frac (990958783913374455106725906713112838237417276136631870008503356755080311610677182206755208020836421966458208211603254707317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanH0_exact : hsum (-q11EdgeS005G020082P08AtanDown ^ 2) 0 6 = q11EdgeS005G020082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge8 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (-11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P08AtanH0 = N3.frac (990958783913374455106725906713112838237417276136631870008503356755080311610677182206755208020836421966458208211603254707317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68bc3a38198d484f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P08AtanH1 = N3.frac (817584688993092208371068087713834043485360543224147168071824549506524673997564806570193196796611401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_525936423f3de69a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11769126281103038616729 : Int) * (817584688993092208371068087713834043485360543224147168071824549506524673997564806570193196796611401 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3207419150085351910802974508046733379519454102619182431300495513069022865806677725658252992016643136364512997904530242443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH1) = N3.frac (-3207419150085351910802974508046733379519454102619182431300495513069022865806677725658252992016643136364512997904530242443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3207419150085351910802974508046733379519454102619182431300495513069022865806677725658252992016643136364512997904530242443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990958783913374455106725906713112838237417276136631870008503356755080311610677182206755208020836421966458208211603254707317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH1)) = N3.frac (990958783913374455106725906713112838237417276136631870008503356755080311610677182206755208020836421966458208211603254707317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990958783913374455106725906713112838237417276136631870008503356755080311610677182206755208020836421966458208211603254707317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990958783913374455106725906713112838237417276136631870008503356755080311610677182206755208020836421966458208211603254707317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P08AtanDown ^ 2)) * q11EdgeS005G020082P08AtanH1)) = q11EdgeS005G020082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P08AtanDown ^ 2) 0 5 q11EdgeS005G020082P08AtanH1 q11EdgeS005G020082P08AtanH0 q11EdgeS005G020082P08AtanH1_exact hBridge33
theorem q11EdgeS005G020082P08AtanP0_exact : (q11EdgeS005G020082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G020082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_efd484b98f653778 : q11EdgeS005G020082P08AtanP1 = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanP1_exact : (q11EdgeS005G020082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G020082P08AtanP1 = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_efd484b98f653778
  have hBridge2 : q11EdgeS005G020082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge10 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11769126281103038616729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P08AtanP0 * (q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11769126281103038616729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11769126281103038616729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P08AtanP0 * (q11EdgeS005G020082P08AtanDown ^ 2)) = q11EdgeS005G020082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08AtanDown ^ 2) 0 q11EdgeS005G020082P08AtanP0 q11EdgeS005G020082P08AtanP1 q11EdgeS005G020082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d661cf865cca0ec9 : q11EdgeS005G020082P08AtanP2 = N3.frac (138512333420550239945216937266235425758659441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanP2_exact : (q11EdgeS005G020082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G020082P08AtanP2 = N3.frac (138512333420550239945216937266235425758659441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d661cf865cca0ec9
  have hBridge2 : q11EdgeS005G020082P08AtanP1 = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_efd484b98f653778
  have hBridge3 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge10 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11769126281103038616729 : Int) * (11769126281103038616729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (138512333420550239945216937266235425758659441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P08AtanP1 * (q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (138512333420550239945216937266235425758659441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138512333420550239945216937266235425758659441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (138512333420550239945216937266235425758659441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P08AtanP1 * (q11EdgeS005G020082P08AtanDown ^ 2)) = q11EdgeS005G020082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08AtanDown ^ 2) 1 q11EdgeS005G020082P08AtanP1 q11EdgeS005G020082P08AtanP2 q11EdgeS005G020082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8081cff54f316e26 : q11EdgeS005G020082P08AtanP3 = N3.frac (1630169143516704573655668190372383837185198059469297565194036388489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanP3_exact : (q11EdgeS005G020082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G020082P08AtanP3 = N3.frac (1630169143516704573655668190372383837185198059469297565194036388489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8081cff54f316e26
  have hBridge2 : q11EdgeS005G020082P08AtanP2 = N3.frac (138512333420550239945216937266235425758659441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d661cf865cca0ec9
  have hBridge3 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge10 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138512333420550239945216937266235425758659441 : Int) * (11769126281103038616729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1630169143516704573655668190372383837185198059469297565194036388489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P08AtanP2 * (q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (1630169143516704573655668190372383837185198059469297565194036388489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1630169143516704573655668190372383837185198059469297565194036388489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1630169143516704573655668190372383837185198059469297565194036388489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P08AtanP2 * (q11EdgeS005G020082P08AtanDown ^ 2)) = q11EdgeS005G020082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08AtanDown ^ 2) 2 q11EdgeS005G020082P08AtanP2 q11EdgeS005G020082P08AtanP3 q11EdgeS005G020082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f1ac02d56193f5f2 : q11EdgeS005G020082P08AtanP4 = N3.frac (19185666509605678933906084661701361539922116611876110848176056025199096985358997418432481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanP4_exact : (q11EdgeS005G020082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G020082P08AtanP4 = N3.frac (19185666509605678933906084661701361539922116611876110848176056025199096985358997418432481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1ac02d56193f5f2
  have hBridge2 : q11EdgeS005G020082P08AtanP3 = N3.frac (1630169143516704573655668190372383837185198059469297565194036388489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8081cff54f316e26
  have hBridge3 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge10 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1630169143516704573655668190372383837185198059469297565194036388489 : Int) * (11769126281103038616729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (19185666509605678933906084661701361539922116611876110848176056025199096985358997418432481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P08AtanP3 * (q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (19185666509605678933906084661701361539922116611876110848176056025199096985358997418432481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19185666509605678933906084661701361539922116611876110848176056025199096985358997418432481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (19185666509605678933906084661701361539922116611876110848176056025199096985358997418432481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P08AtanP3 * (q11EdgeS005G020082P08AtanDown ^ 2)) = q11EdgeS005G020082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08AtanDown ^ 2) 3 q11EdgeS005G020082P08AtanP3 q11EdgeS005G020082P08AtanP4 q11EdgeS005G020082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c7cd9b2d82b045fd : q11EdgeS005G020082P08AtanP5 = N3.frac (225798531938678599426055833726433066653318085526747309105419568516415422333351769657276171020602725849723574649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanP5_exact : (q11EdgeS005G020082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G020082P08AtanP5 = N3.frac (225798531938678599426055833726433066653318085526747309105419568516415422333351769657276171020602725849723574649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7cd9b2d82b045fd
  have hBridge2 : q11EdgeS005G020082P08AtanP4 = N3.frac (19185666509605678933906084661701361539922116611876110848176056025199096985358997418432481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1ac02d56193f5f2
  have hBridge3 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge10 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19185666509605678933906084661701361539922116611876110848176056025199096985358997418432481 : Int) * (11769126281103038616729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (225798531938678599426055833726433066653318085526747309105419568516415422333351769657276171020602725849723574649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P08AtanP4 * (q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (225798531938678599426055833726433066653318085526747309105419568516415422333351769657276171020602725849723574649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225798531938678599426055833726433066653318085526747309105419568516415422333351769657276171020602725849723574649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (225798531938678599426055833726433066653318085526747309105419568516415422333351769657276171020602725849723574649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P08AtanP4 * (q11EdgeS005G020082P08AtanDown ^ 2)) = q11EdgeS005G020082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08AtanDown ^ 2) 4 q11EdgeS005G020082P08AtanP4 q11EdgeS005G020082P08AtanP5 q11EdgeS005G020082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5663141c1c29a0cd : q11EdgeS005G020082P08AtanP6 = N3.frac (2657451436473986153307865598420105455564483084816610836969338601419170345674264138938058247101276104330116320018213578627854131703121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanP6_exact : (q11EdgeS005G020082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G020082P08AtanP6 = N3.frac (2657451436473986153307865598420105455564483084816610836969338601419170345674264138938058247101276104330116320018213578627854131703121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5663141c1c29a0cd
  have hBridge2 : q11EdgeS005G020082P08AtanP5 = N3.frac (225798531938678599426055833726433066653318085526747309105419568516415422333351769657276171020602725849723574649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7cd9b2d82b045fd
  have hBridge3 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108485604027 : Int) * (108485604027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11769126281103038616729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P08AtanDown ^ 2) = (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanDown) := pow_two q11EdgeS005G020082P08AtanDown
  have hBridge10 : (q11EdgeS005G020082P08AtanDown ^ 2) = N3.frac (11769126281103038616729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225798531938678599426055833726433066653318085526747309105419568516415422333351769657276171020602725849723574649 : Int) * (11769126281103038616729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2657451436473986153307865598420105455564483084816610836969338601419170345674264138938058247101276104330116320018213578627854131703121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P08AtanP5 * (q11EdgeS005G020082P08AtanDown ^ 2)) = N3.frac (2657451436473986153307865598420105455564483084816610836969338601419170345674264138938058247101276104330116320018213578627854131703121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2657451436473986153307865598420105455564483084816610836969338601419170345674264138938058247101276104330116320018213578627854131703121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2657451436473986153307865598420105455564483084816610836969338601419170345674264138938058247101276104330116320018213578627854131703121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P08AtanP5 * (q11EdgeS005G020082P08AtanDown ^ 2)) = q11EdgeS005G020082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P08AtanDown ^ 2) 5 q11EdgeS005G020082P08AtanP5 q11EdgeS005G020082P08AtanP6 q11EdgeS005G020082P08AtanP5_exact hBridge19
def q11EdgeS005G020082P08AtanSeries : QI := ⟨((1689548676424599751099060221924072882051831251168316937788325004678995943295623832305056436179784669964802492134148346895894633449926745291840159890180124218197 : Rat) / (5005 * 2 ^ 520)), ((1689548676440446089916070653431461585465067797525669593728255538099408165673144125350512475885896911041077243335019261373329220272942043140374986490921179114667 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G020082P08AtanShifted : QI := ⟨((1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G020082P08AtanPositive : QI := ⟨((1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G020082P08AtanValue : QI := ⟨((-815672554997 : Rat) / 1099511627776), ((-815672554995 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c9e22dc1cf2733ff : q11EdgeS005G020082P08AtanSeries.lo = N3.frac (1689548676424599751099060221924072882051831251168316937788325004678995943295623832305056436179784669964802492134148346895894633449926745291840159890180124218197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c753408dd5260caf : q11EdgeS005G020082P08AtanSeries.hi = N3.frac (1689548676440446089916070653431461585465067797525669593728255538099408165673144125350512475885896911041077243335019261373329220272942043140374986490921179114667) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanSeries_exact : atser q11EdgeS005G020082P08AtanRatio = q11EdgeS005G020082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082P08AtanRatio q11EdgeS005G020082P08AtanDown q11EdgeS005G020082P08AtanUp q11EdgeS005G020082P08AtanH0 q11EdgeS005G020082P08AtanP6 q11EdgeS005G020082P08AtanSeries
    q11EdgeS005G020082P08AtanDown_exact q11EdgeS005G020082P08AtanUp_exact q11EdgeS005G020082P08AtanH0_exact q11EdgeS005G020082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P08AtanDown = N3.frac (108485604027) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P08AtanUp = N3.frac (27121401007) (274877906944) := by simp only [q11EdgeS005G020082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P08AtanH0 = N3.frac (990958783913374455106725906713112838237417276136631870008503356755080311610677182206755208020836421966458208211603254707317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68bc3a38198d484f
  have hBridge7 : q11EdgeS005G020082P08AtanP6 = N3.frac (2657451436473986153307865598420105455564483084816610836969338601419170345674264138938058247101276104330116320018213578627854131703121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5663141c1c29a0cd
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (108485604027 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G020082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (108485604027 : Int) * (990958783913374455106725906713112838237417276136631870008503356755080311610677182206755208020836421966458208211603254707317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (107504762238703798606085154740101300457594555234127561399211032283831958305979695374206175541868474438792669851687910517002415841565559 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanH0) = N3.frac (107504762238703798606085154740101300457594555234127561399211032283831958305979695374206175541868474438792669851687910517002415841565559) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (108485604027 : Int) * (2657451436473986153307865598420105455564483084816610836969338601419170345674264138938058247101276104330116320018213578627854131703121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (288295224258299206914038023534738957247950955704354299171612720253646094367678931701440299275290760020754139184346331718936013324660691926068267 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanP6) = N3.frac (288295224258299206914038023534738957247950955704354299171612720253646094367678931701440299275290760020754139184346331718936013324660691926068267) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (288295224258299206914038023534738957247950955704354299171612720253646094367678931701440299275290760020754139184346331718936013324660691926068267 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (288295224258299206914038023534738957247950955704354299171612720253646094367678931701440299275290760020754139184346331718936013324660691926068267 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanP6) / (13 : Rat)) = N3.frac (288295224258299206914038023534738957247950955704354299171612720253646094367678931701440299275290760020754139184346331718936013324660691926068267) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((107504762238703798606085154740101300457594555234127561399211032283831958305979695374206175541868474438792669851687910517002415841565559 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (288295224258299206914038023534738957247950955704354299171612720253646094367678931701440299275290760020754139184346331718936013324660691926068267 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1689548676424599751099060221924072882051831251168316937788325004678995943295623832305056436179784669964802492134148346895894633449926745291840159890180124218197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanH0) - ((q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanP6) / (13 : Rat))) = N3.frac (1689548676424599751099060221924072882051831251168316937788325004678995943295623832305056436179784669964802492134148346895894633449926745291840159890180124218197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((107504762238703798606085154740101300457594555234127561399211032283831958305979695374206175541868474438792669851687910517002415841565559 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (288295224258299206914038023534738957247950955704354299171612720253646094367678931701440299275290760020754139184346331718936013324660691926068267 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1689548676424821738421739112313396691329953000165397860024217357489358085090219139797719548957194778995244466019364327583066580125350326022100148622963196783787 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanH0) + ((q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanP6) / (13 : Rat))) = N3.frac (1689548676424821738421739112313396691329953000165397860024217357489358085090219139797719548957194778995244466019364327583066580125350326022100148622963196783787) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((27121401007 : Int) * 1099511627776 - (108485604027 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G020082P08AtanUp - q11EdgeS005G020082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1689548676424821738421739112313396691329953000165397860024217357489358085090219139797719548957194778995244466019364327583066580125350326022100148622963196783787 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1689548676440446089916070653431461585465067797525669593728255538099408165673144125350512475885896911041077243335019261373329220272942043140374986490921179114667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanH0) + ((q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P08AtanUp - q11EdgeS005G020082P08AtanDown)) = N3.frac (1689548676440446089916070653431461585465067797525669593728255538099408165673144125350512475885896911041077243335019261373329220272942043140374986490921179114667) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G020082P08AtanSeries.lo = N3.frac (1689548676424599751099060221924072882051831251168316937788325004678995943295623832305056436179784669964802492134148346895894633449926745291840159890180124218197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9e22dc1cf2733ff
  have hBridge52 : q11EdgeS005G020082P08AtanSeries.hi = N3.frac (1689548676440446089916070653431461585465067797525669593728255538099408165673144125350512475885896911041077243335019261373329220272942043140374986490921179114667) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c753408dd5260caf
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1689548676424599751099060221924072882051831251168316937788325004678995943295623832305056436179784669964802492134148346895894633449926745291840159890180124218197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1689548676424599751099060221924072882051831251168316937788325004678995943295623832305056436179784669964802492134148346895894633449926745291840159890180124218197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanH0) - ((q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanP6) / (13 : Rat))) = q11EdgeS005G020082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1689548676440446089916070653431461585465067797525669593728255538099408165673144125350512475885896911041077243335019261373329220272942043140374986490921179114667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1689548676440446089916070653431461585465067797525669593728255538099408165673144125350512475885896911041077243335019261373329220272942043140374986490921179114667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanH0) + ((q11EdgeS005G020082P08AtanDown * q11EdgeS005G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P08AtanUp - q11EdgeS005G020082P08AtanDown)) = q11EdgeS005G020082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fb05745e49a6d418 : q11EdgeS005G020082P08AtanShifted.lo = N3.frac (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7515d9c7cc4095c : q11EdgeS005G020082P08AtanShifted.hi = N3.frac (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanShifted_exact : atanS q11EdgeS005G020082P08AtanReduced = q11EdgeS005G020082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082P08AtanReduced q11EdgeS005G020082P08AtanRatio q11EdgeS005G020082P08AtanIndex q11EdgeS005G020082P08AtanSeries q11EdgeS005G020082P08AtanShifted
    q11EdgeS005G020082P08AtanIndex_exact q11EdgeS005G020082P08AtanRatio_exact q11EdgeS005G020082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P08AtanSeries.lo = N3.frac (1689548676424599751099060221924072882051831251168316937788325004678995943295623832305056436179784669964802492134148346895894633449926745291840159890180124218197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9e22dc1cf2733ff
  have hBridge9 : q11EdgeS005G020082P08AtanSeries.hi = N3.frac (1689548676440446089916070653431461585465067797525669593728255538099408165673144125350512475885896911041077243335019261373329220272942043140374986490921179114667) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c753408dd5260caf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1689548676424599751099060221924072882051831251168316937788325004678995943295623832305056436179784669964802492134148346895894633449926745291840159890180124218197 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G020082P08AtanSeries.lo) = N3.frac (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1689548676440446089916070653431461585465067797525669593728255538099408165673144125350512475885896911041077243335019261373329220272942043140374986490921179114667 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G020082P08AtanSeries.hi) = N3.frac (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082P08AtanShifted.lo = N3.frac (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb05745e49a6d418
  have hBridge21 : q11EdgeS005G020082P08AtanShifted.hi = N3.frac (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7515d9c7cc4095c
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G020082P08AtanSeries.lo) = q11EdgeS005G020082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G020082P08AtanSeries.hi) = q11EdgeS005G020082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e08aa8c9f80a995a : q11EdgeS005G020082P08AtanPositive.lo = N3.frac (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c71244d21a5c3562 : q11EdgeS005G020082P08AtanPositive.hi = N3.frac (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P08AtanPositive_exact : atanP q11EdgeS005G020082P08AtanMagnitude = q11EdgeS005G020082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082P08AtanMagnitude q11EdgeS005G020082P08AtanReduced q11EdgeS005G020082P08AtanShifted q11EdgeS005G020082P08AtanPositive
    q11EdgeS005G020082P08AtanReduced_exact q11EdgeS005G020082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P08AtanMagnitude = N3.frac (20225652503300622283649) (22068663097650000000000) := by simp only [q11EdgeS005G020082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (20225652503300622283649 : Int) * 1 ≤ (1 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P08AtanShifted.lo = N3.frac (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb05745e49a6d418
  have hBridge10 : q11EdgeS005G020082P08AtanShifted.hi = N3.frac (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7515d9c7cc4095c
  have hBridge11 : q11EdgeS005G020082P08AtanPositive.lo = N3.frac (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e08aa8c9f80a995a
  have hBridge12 : q11EdgeS005G020082P08AtanPositive.hi = N3.frac (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c71244d21a5c3562
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G020082P08AtanShifted.lo = q11EdgeS005G020082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G020082P08AtanShifted.hi = q11EdgeS005G020082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G020082P08AtanValue_exact : atanI q11EdgeS005G020082P08AtanArgument = q11EdgeS005G020082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082P08AtanArgument q11EdgeS005G020082P08AtanMagnitude q11EdgeS005G020082P08AtanPositive q11EdgeS005G020082P08AtanValue
    q11EdgeS005G020082P08AtanMagnitude_exact q11EdgeS005G020082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P08AtanArgument = N3.frac (-20225652503300622283649) (22068663097650000000000) := by simp only [q11EdgeS005G020082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-20225652503300622283649 : Int) * 1 < (0 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P08AtanPositive.lo = N3.frac (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e08aa8c9f80a995a
  have hBridge10 : q11EdgeS005G020082P08AtanPositive.hi = N3.frac (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c71244d21a5c3562
  have hBridge11 : (-q11EdgeS005G020082P08AtanPositive.hi) = N3.frac (-1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-815672554997 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 874417056840768866350450994449228685408668642554413301650813408199535712666899770419824006652430602683401478722892411247461708332862541857067932685261181171383878386697895936 rfl
  have hInt14 : (-1215396375994135285900801504006450944666955809190161179601939522062058771316421460877478571263220412485849963573251333507516797066879954974958172972726172545087257053481713339 : Int) * 1099511627776 < ((-815672554997 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 763914942411250139591150448812984690275760701490140625485573921532579252433639844299252674556684427970617306682951404292651528568353097366122995373221506828616121613302104063 rfl
  have hBridge15 : (rdn (-q11EdgeS005G020082P08AtanPositive.hi)) = N3.frac (-815672554997) 1099511627776 := root129_rdn_cert (-815672554997 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G020082P08AtanPositive.lo) = N3.frac (-1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-815672554995 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 897694116528667966573107089888147411522448290288146001866730147534035158883351152089245998598646814265822594428921859578019133521504926132362160134350174649802289994293837823 rfl
  have hInt19 : (-1215396375992624061265277747249490499813652018801381172958057982215731862807688671089035209835668678005305734380362481912471204678510158346409291024664196513058012963802136901 : Int) * 1099511627776 ≤ (-815672554995 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 740637882723351039368494353374065964161981053756407925269657182198079806217188462629830682610468216388196190976921955962094103379710713090828767924132513350197710005706162176 rfl
  have hBridge20 : (rup (-q11EdgeS005G020082P08AtanPositive.lo)) = N3.frac (-815672554995) 1099511627776 := root129_rup_cert (-815672554995 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G020082P08AtanValue.lo = N3.frac (-815672554997) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G020082P08AtanValue.hi = N3.frac (-815672554995) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-815672554997 : Int) * 1099511627776 = (-815672554997 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G020082P08AtanPositive.hi)) = q11EdgeS005G020082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-815672554995 : Int) * 1099511627776 = (-815672554995 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G020082P08AtanPositive.lo)) = q11EdgeS005G020082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G020082P08 : EV := ⟨⟨((-11395928879 : Rat) / 274877906944), ((-5697964439 : Rat) / 137438953472)⟩, ⟨((525287260339 : Rat) / 2199023255552), ((525287260343 : Rat) / 2199023255552)⟩, ⟨((-815672554997 : Rat) / 1099511627776), ((-815672554995 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G020082P08AtU_exact : edge q11EdgeS005G020082P08U q11EdgeS005G020082Y = q11EdgeS005G020082P08 := by
  refine q11Edge082_exact q11EdgeS005G020082P08U q11EdgeS005G020082Y q11EdgeS005G020082P08LogArgument q11EdgeS005G020082P08AtanArgument q11EdgeS005G020082P08LogValue q11EdgeS005G020082P08AtanValue q11EdgeS005G020082P08
    q11EdgeS005G020082P08LogArgument_exact q11EdgeS005G020082P08AtanArgument_exact q11EdgeS005G020082P08LogValue_exact q11EdgeS005G020082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P08U = N3.frac (-20225652503300622283649) (23574241182188703245000) := by simp only [q11EdgeS005G020082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-20225652503300622283649 : Int) * 1 < (0 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G020082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082P08LogValue.lo = N3.frac (525287260339) (1099511627776) := by simp only [q11EdgeS005G020082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082P08LogValue.hi = N3.frac (525287260343) (1099511627776) := by simp only [q11EdgeS005G020082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (525287260339 : Int) * (2199023255552 : Int) = (525287260339 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.lo) = N3.frac (525287260339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (525287260343 : Int) * (2199023255552 : Int) = (525287260343 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.hi) = N3.frac (525287260343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082P08AtanValue.lo = N3.frac (-815672554997) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082P08AtanValue.hi = N3.frac (-815672554995) (1099511627776) := by simp only [q11EdgeS005G020082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((525287260343 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1673735995209 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1673735995209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-20225652503300622283649 : Int) * (-1673735995209 : Int) * (51840304591624631366617126666240000 : Int) = (33852402621363269195232261303037641 : Int) * 23574241182188703245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.hi) - (1 : Rat))) = N3.frac (33852402621363269195232261303037641) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (-815672554997 : Int) * (40500237962206743255169630208 : Int) = (-28126254397231537510089140625 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082P08AtanValue.lo) = N3.frac (-28126254397231537510089140625) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((33852402621363269195232261303037641 : Int) * 40500237962206743255169630208 + (-28126254397231537510089140625 : Int) * 51840304591624631366617126666240000) * (51840304591624631366617126666240000 : Int) = (-2149203007093098817681838696962359 : Int) * 51840304591624631366617126666240000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P08AtanValue.lo)) = N3.frac (-2149203007093098817681838696962359) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((525287260339 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1673735995213 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1673735995213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-20225652503300622283649 : Int) * (-1673735995213 : Int) * (51840304591624631366617126666240000 : Int) = (33852402621444171805245463792172237 : Int) * 23574241182188703245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.lo) - (1 : Rat))) = N3.frac (33852402621444171805245463792172237) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (-815672554995 : Int) * (40500237962206743255169630208 : Int) = (-28126254397162572937908984375 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082P08AtanValue.hi) = N3.frac (-28126254397162572937908984375) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((33852402621444171805245463792172237 : Int) * 40500237962206743255169630208 + (-28126254397162572937908984375 : Int) * 51840304591624631366617126666240000) * (51840304591624631366617126666240000 : Int) = (-2149203006923921555278036207827763 : Int) * 51840304591624631366617126666240000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P08AtanValue.hi)) = N3.frac (-2149203006923921555278036207827763) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (51840304591624631366617126666240000 : Nat) := by decide +kernel
  have hInt79 : (-45583715516 : Int) * 51840304591624631366617126666240000 ≤ (-2149203007093098817681838696962359 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2149203007093098817681838696962359 : Int) * 1099511627776 < ((-45583715516 : Int)+1) * 51840304591624631366617126666240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P08AtanValue.lo))) = N3.frac (-45583715516) 1099511627776 := root129_rdn_cert (-45583715516 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (51840304591624631366617126666240000 : Nat) := by decide +kernel
  have hInt83 : ((-45583715512 : Int)-1) * 51840304591624631366617126666240000 < (-2149203006923921555278036207827763 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2149203006923921555278036207827763 : Int) * 1099511627776 ≤ (-45583715512 : Int) * 51840304591624631366617126666240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P08AtanValue.hi))) = N3.frac (-45583715512) 1099511627776 := root129_rup_cert (-45583715512 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082P08.g.lo = N3.frac (-11395928879) (274877906944) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-45583715516 : Int) * 274877906944 = (-11395928879 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P08AtanValue.lo))) = q11EdgeS005G020082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082P08.g.hi = N3.frac (-5697964439) (137438953472) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-45583715512 : Int) * 137438953472 = (-5697964439 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P08AtanValue.hi))) = q11EdgeS005G020082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082P08.l.lo = N3.frac (525287260339) (2199023255552) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (525287260339 : Int) * 2199023255552 = (525287260339 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.lo) = q11EdgeS005G020082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082P08.l.hi = N3.frac (525287260343) (2199023255552) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (525287260343 : Int) * 2199023255552 = (525287260343 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P08LogValue.hi) = q11EdgeS005G020082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082P08.a.lo = N3.frac (-815672554997) (1099511627776) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-815672554997 : Int) * 1099511627776 = (-815672554997 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082P08AtanValue.lo = q11EdgeS005G020082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082P08.a.hi = N3.frac (-815672554995) (1099511627776) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-815672554995 : Int) * 1099511627776 = (-815672554995 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082P08AtanValue.hi = q11EdgeS005G020082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082P08_exact : edge (q11EdgeS005G020082X - pinnedEdge 8) q11EdgeS005G020082Y = q11EdgeS005G020082P08 := by
  rw [q11EdgeS005G020082P08U_exact]
  exact q11EdgeS005G020082P08AtU_exact

end Li2Lean.P0.Q11Data
end
