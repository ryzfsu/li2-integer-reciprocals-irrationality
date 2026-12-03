/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G007.Coordinates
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

def q11EdgeS005G007082P00U : Rat := ((3550744575520789191 : Rat) / 3904186467964045000)
def q11EdgeS005G007082P00LogArgument : Rat := ((32579275553890806183594999031462434481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082P00AtanArgument : Rat := ((3550744575520789191 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082P00U_exact : q11EdgeS005G007082X - pinnedEdge 0 = q11EdgeS005G007082P00U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 32 - (8 : Int) * 3904186467964045000) * (3904186467964045000 : Int) = (3550744575520789191 : Int) * 3904186467964045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X - pinnedEdge 0) = N3.frac (3550744575520789191) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082P00U = N3.frac (3550744575520789191) (3904186467964045000) := by simp only [q11EdgeS005G007082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3550744575520789191 : Int) * 3904186467964045000 = (3550744575520789191 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X - pinnedEdge 0) = q11EdgeS005G007082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082P00LogArgument_exact : q11EdgeS005G007082P00U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082P00LogArgument := by
  have hBridge1 : q11EdgeS005G007082P00U = N3.frac (3550744575520789191) (3904186467964045000) := by simp only [q11EdgeS005G007082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3550744575520789191 : Int) * (3550744575520789191 : Int) * (15242671976633564975087412762025000000 : Int) = (12607787040590309414594999031462434481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P00U * q11EdgeS005G007082P00U) = N3.frac (12607787040590309414594999031462434481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00U ^ 2) = (q11EdgeS005G007082P00U * q11EdgeS005G007082P00U) := pow_two q11EdgeS005G007082P00U
  have hBridge8 : (q11EdgeS005G007082P00U ^ 2) = N3.frac (12607787040590309414594999031462434481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (609706879065342599003496510481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (893789427400000 : Int) * (893789427400000 : Int) * (609706879065342599003496510481 : Int) = (798859540532019870760000000000 : Int) * 780837293592809 * 780837293592809 := by decide +kernel
  have hBridge14 : (q11EdgeS005G007082Y * q11EdgeS005G007082Y) = N3.frac (798859540532019870760000000000) (609706879065342599003496510481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G007082Y ^ 2) = (q11EdgeS005G007082Y * q11EdgeS005G007082Y) := pow_two q11EdgeS005G007082Y
  have hBridge16 : (q11EdgeS005G007082Y ^ 2) = N3.frac (798859540532019870760000000000) (609706879065342599003496510481) := hBridge15.trans hBridge14
  have hInt17 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (609706879065342599003496510481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((12607787040590309414594999031462434481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (32579275553890806183594999031462434481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082P00U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (32579275553890806183594999031462434481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082P00LogArgument = N3.frac (32579275553890806183594999031462434481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32579275553890806183594999031462434481 : Int) * 15242671976633564975087412762025000000 = (32579275553890806183594999031462434481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082P00U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082P00AtanArgument_exact : q11EdgeS005G007082P00U / q11EdgeS005G007082Y = q11EdgeS005G007082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G007082P00U = N3.frac (3550744575520789191) (3904186467964045000) := by simp only [q11EdgeS005G007082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3550744575520789191 : Int) * 780837293592809 * (4468947137000000000 : Int) = (3550744575520789191 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P00U / q11EdgeS005G007082Y) = N3.frac (3550744575520789191) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082P00AtanArgument = N3.frac (3550744575520789191) (4468947137000000000) := by simp only [q11EdgeS005G007082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3550744575520789191 : Int) * 4468947137000000000 = (3550744575520789191 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P00U / q11EdgeS005G007082Y) = q11EdgeS005G007082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082P00LogK : Int := 1
def q11EdgeS005G007082P00LogDown : Rat := ((1175033234033 : Rat) / 1099511627776)
def q11EdgeS005G007082P00LogUp : Rat := ((587516617017 : Rat) / 549755813888)
def q11EdgeS005G007082P00LogY : Rat := ((75521606257 : Rat) / 2274544861809)
theorem q11EdgeS005G007082P00LogK_exact : logRed q11EdgeS005G007082P00LogArgument = q11EdgeS005G007082P00LogK := by
  have hBridge1 : q11EdgeS005G007082P00LogArgument = N3.frac (32579275553890806183594999031462434481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2769086725755579103317796011317403921 : Int) * 32579275553890806183594999031462434481 + (-5918571206498977531581725925574776059 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082P00LogArgument.num = (32579275553890806183594999031462434481 : Int) ∧ q11EdgeS005G007082P00LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (2769086725755579103317796011317403921) (-5918571206498977531581725925574776059) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 32579275553890806183594999031462434481 := by decide +kernel
  have hInt6 : (32579275553890806183594999031462434481 : Nat) < 2 ^ (124 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 32579275553890806183594999031462434481 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 15242671976633564975087412762025000000 := by decide +kernel
  have hInt9 : (15242671976633564975087412762025000000 : Nat) < 2 ^ (123 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 15242671976633564975087412762025000000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32579275553890806183594999031462434481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (32579275553890806183594999031462434481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P00LogArgument / pow2z (1 : Int)) = N3.frac (32579275553890806183594999031462434481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (30485343953267129950174825524050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (32579275553890806183594999031462434481 : Int) * 3 ≤ (4 : Int) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082P00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (30485343953267129950174825524050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 30485343953267129950174825524050000000 ≤ (32579275553890806183594999031462434481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 123 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 32579275553890806183594999031462434481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082P00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G007082P00LogDown_exact : rdn (q11EdgeS005G007082P00LogArgument / pow2z q11EdgeS005G007082P00LogK) = q11EdgeS005G007082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P00LogArgument = N3.frac (32579275553890806183594999031462434481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32579275553890806183594999031462434481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (32579275553890806183594999031462434481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P00LogArgument / pow2z q11EdgeS005G007082P00LogK) = N3.frac (32579275553890806183594999031462434481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : (1175033234033 : Int) * 30485343953267129950174825524050000000 ≤ (32579275553890806183594999031462434481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (32579275553890806183594999031462434481 : Int) * 1099511627776 < ((1175033234033 : Int)+1) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082P00LogArgument / pow2z q11EdgeS005G007082P00LogK)) = N3.frac (1175033234033) 1099511627776 := root129_rdn_cert (1175033234033 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P00LogDown = N3.frac (1175033234033) (1099511627776) := by simp only [q11EdgeS005G007082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1175033234033 : Int) * 1099511627776 = (1175033234033 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082P00LogArgument / pow2z q11EdgeS005G007082P00LogK)) = q11EdgeS005G007082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P00LogUp_exact : rup (q11EdgeS005G007082P00LogArgument / pow2z q11EdgeS005G007082P00LogK) = q11EdgeS005G007082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P00LogArgument = N3.frac (32579275553890806183594999031462434481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32579275553890806183594999031462434481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (32579275553890806183594999031462434481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P00LogArgument / pow2z q11EdgeS005G007082P00LogK) = N3.frac (32579275553890806183594999031462434481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : ((1175033234034 : Int)-1) * 30485343953267129950174825524050000000 < (32579275553890806183594999031462434481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (32579275553890806183594999031462434481 : Int) * 1099511627776 ≤ (1175033234034 : Int) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082P00LogArgument / pow2z q11EdgeS005G007082P00LogK)) = N3.frac (1175033234034) 1099511627776 := root129_rup_cert (1175033234034 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P00LogUp = N3.frac (587516617017) (549755813888) := by simp only [q11EdgeS005G007082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1175033234034 : Int) * 549755813888 = (587516617017 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082P00LogArgument / pow2z q11EdgeS005G007082P00LogK)) = q11EdgeS005G007082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P00LogY_exact : logCoordinate q11EdgeS005G007082P00LogDown = q11EdgeS005G007082P00LogY := by
  have hBridge1 : q11EdgeS005G007082P00LogDown = N3.frac (1175033234033) (1099511627776) := by simp only [q11EdgeS005G007082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1175033234033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (75521606257 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082P00LogDown - (1 : Rat)) = N3.frac (75521606257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1175033234033 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2274544861809 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P00LogDown + (1 : Rat)) = N3.frac (2274544861809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75521606257 : Int) * 1099511627776 * (2274544861809 : Int) = (75521606257 : Int) * 1099511627776 * (2274544861809 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082P00LogDown - (1 : Rat)) / (q11EdgeS005G007082P00LogDown + (1 : Rat))) = N3.frac (75521606257) (2274544861809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082P00LogDown = ((q11EdgeS005G007082P00LogDown - (1 : Rat)) / (q11EdgeS005G007082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082P00LogDown = N3.frac (75521606257) (2274544861809) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (75521606257 : Int) * 2274544861809 = (75521606257 : Int) * 2274544861809 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082P00LogDown = q11EdgeS005G007082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082P00LogH0 : Rat := ((158607222742675394216312193268758738155848585660752782351735695683539671505410238894484733719171491099805364366759134067748908 : Rat) / 158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265)
def q11EdgeS005G007082P00LogH1 : Rat := ((10222106984749464010652763981407524029732488632478405304124323788235066276154565134153732760862254707 : Rat) / 30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065)
def q11EdgeS005G007082P00LogH2 : Rat := ((1185652451625011018282644371107731305200215277019241144672721237189401630048 : Rat) / 5923593695261153104906785843465614365750333675480770896613230601507744971865)
def q11EdgeS005G007082P00LogH3 : Rat := ((32741665386763126030266047391815077126533527903615 : Rat) / 228995128659025446468158864713651405161798508162533)
def q11EdgeS005G007082P00LogH4 : Rat := ((703215175670415901829972 : Rat) / 6323233068022105774919699)
def q11EdgeS005G007082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P00LogP1 : Rat := ((5703513011637341550049 : Rat) / 5173554328381722906752481)
def q11EdgeS005G007082P00LogP2 : Rat := ((32530060673916457767716962626496861971902401 : Rat) / 26765664388717259976797789382115099304625799655361)
def q11EdgeS005G007082P00LogP3 : Rat := ((185535624323034704498307644842833760959698172773646089938684767649 : Rat) / 138473618850260721932885902834261115043514293712537501479270325749531700641)
def q11EdgeS005G007082P00LogP4 : Rat := ((1058204847448686066505989764702441473005100625247098807129313373092452794320799069564801 : Rat) / 716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321)
def q11EdgeS005G007082P00LogP5 : Rat := ((6035485116401289052913635093028519702928979521120836759042823400305157295503792913695316074282518249190225249 : Rat) / 3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401)
def q11EdgeS005G007082P00LogP6 : Rat := ((34423467892938267049849651970080028889643248568893934571760747003655976588827312453435983433401060151395595728174242538257116987201 : Rat) / 19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881)
theorem q11EdgeS005G007082P00LogH6_exact : hsum (q11EdgeS005G007082P00LogY ^ 2) 6 0 = q11EdgeS005G007082P00LogH6 := by
  have hBridge1 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge8 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082P00LogH5_exact : hsum (q11EdgeS005G007082P00LogY ^ 2) 5 1 = q11EdgeS005G007082P00LogH5 := by
  have hBridge1 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge8 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5703513011637341550049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5173554328381722906752481 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH6)) = q11EdgeS005G007082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 5 0 q11EdgeS005G007082P00LogH6 q11EdgeS005G007082P00LogH5 q11EdgeS005G007082P00LogH6_exact hBridge32
theorem q11EdgeS005G007082P00LogH4_exact : hsum (q11EdgeS005G007082P00LogY ^ 2) 4 2 = q11EdgeS005G007082P00LogH4 := by
  have hBridge1 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge8 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P00LogH4 = N3.frac (703215175670415901829972) (6323233068022105774919699) := by simp only [q11EdgeS005G007082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56909097612198951974277291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5703513011637341550049 : Int) * (1 : Int) * (56909097612198951974277291 : Int) = (5703513011637341550049 : Int) * 5173554328381722906752481 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH5) = N3.frac (5703513011637341550049) (56909097612198951974277291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56909097612198951974277291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6323233068022105774919699 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56909097612198951974277291 + (5703513011637341550049 : Int) * 9) * (6323233068022105774919699 : Int) = (703215175670415901829972 : Int) * 9 * 56909097612198951974277291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH5)) = N3.frac (703215175670415901829972) (6323233068022105774919699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6323233068022105774919699 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6323233068022105774919699 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (703215175670415901829972 : Int) * 6323233068022105774919699 = (703215175670415901829972 : Int) * 6323233068022105774919699 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH5)) = q11EdgeS005G007082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 4 1 q11EdgeS005G007082P00LogH5 q11EdgeS005G007082P00LogH4 q11EdgeS005G007082P00LogH5_exact hBridge32
theorem q11EdgeS005G007082P00LogH3_exact : hsum (q11EdgeS005G007082P00LogY ^ 2) 3 3 = q11EdgeS005G007082P00LogH3 := by
  have hBridge1 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge8 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P00LogH3 = N3.frac (32741665386763126030266047391815077126533527903615) (228995128659025446468158864713651405161798508162533) := by simp only [q11EdgeS005G007082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P00LogH4 = N3.frac (703215175670415901829972) (6323233068022105774919699) := by simp only [q11EdgeS005G007082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6323233068022105774919699 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32713589808432206638308409244807343594542644023219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5703513011637341550049 : Int) * (703215175670415901829972 : Int) * (32713589808432206638308409244807343594542644023219 : Int) = (4010796904417055993948306715390504570126268628 : Int) * 5173554328381722906752481 * 6323233068022105774919699 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH4) = N3.frac (4010796904417055993948306715390504570126268628) (32713589808432206638308409244807343594542644023219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32713589808432206638308409244807343594542644023219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (228995128659025446468158864713651405161798508162533 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 32713589808432206638308409244807343594542644023219 + (4010796904417055993948306715390504570126268628 : Int) * 7) * (228995128659025446468158864713651405161798508162533 : Int) = (32741665386763126030266047391815077126533527903615 : Int) * 7 * 32713589808432206638308409244807343594542644023219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH4)) = N3.frac (32741665386763126030266047391815077126533527903615) (228995128659025446468158864713651405161798508162533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228995128659025446468158864713651405161798508162533 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (228995128659025446468158864713651405161798508162533 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32741665386763126030266047391815077126533527903615 : Int) * 228995128659025446468158864713651405161798508162533 = (32741665386763126030266047391815077126533527903615 : Int) * 228995128659025446468158864713651405161798508162533 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH4)) = q11EdgeS005G007082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 3 2 q11EdgeS005G007082P00LogH4 q11EdgeS005G007082P00LogH3 q11EdgeS005G007082P00LogH4_exact hBridge32
theorem q11EdgeS005G007082P00LogH2_exact : hsum (q11EdgeS005G007082P00LogY ^ 2) 2 4 = q11EdgeS005G007082P00LogH2 := by
  have hBridge1 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge8 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P00LogH2 = N3.frac (1185652451625011018282644371107731305200215277019241144672721237189401630048) (5923593695261153104906785843465614365750333675480770896613230601507744971865) := by simp only [q11EdgeS005G007082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P00LogH3 = N3.frac (32741665386763126030266047391815077126533527903615) (228995128659025446468158864713651405161798508162533) := by simp only [q11EdgeS005G007082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (228995128659025446468158864713651405161798508162533 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1184718739052230620981357168693122873150066735096154179322646120301548994373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5703513011637341550049 : Int) * (32741665386763126030266047391815077126533527903615 : Int) * (1184718739052230620981357168693122873150066735096154179322646120301548994373 : Int) = (186742514556079460257440482921686410029708384617393070015023377570527135 : Int) * 5173554328381722906752481 * 228995128659025446468158864713651405161798508162533 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH3) = N3.frac (186742514556079460257440482921686410029708384617393070015023377570527135) (1184718739052230620981357168693122873150066735096154179322646120301548994373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1184718739052230620981357168693122873150066735096154179322646120301548994373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5923593695261153104906785843465614365750333675480770896613230601507744971865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1184718739052230620981357168693122873150066735096154179322646120301548994373 + (186742514556079460257440482921686410029708384617393070015023377570527135 : Int) * 5) * (5923593695261153104906785843465614365750333675480770896613230601507744971865 : Int) = (1185652451625011018282644371107731305200215277019241144672721237189401630048 : Int) * 5 * 1184718739052230620981357168693122873150066735096154179322646120301548994373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH3)) = N3.frac (1185652451625011018282644371107731305200215277019241144672721237189401630048) (5923593695261153104906785843465614365750333675480770896613230601507744971865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5923593695261153104906785843465614365750333675480770896613230601507744971865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5923593695261153104906785843465614365750333675480770896613230601507744971865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1185652451625011018282644371107731305200215277019241144672721237189401630048 : Int) * 5923593695261153104906785843465614365750333675480770896613230601507744971865 = (1185652451625011018282644371107731305200215277019241144672721237189401630048 : Int) * 5923593695261153104906785843465614365750333675480770896613230601507744971865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH3)) = q11EdgeS005G007082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 2 3 q11EdgeS005G007082P00LogH3 q11EdgeS005G007082P00LogH2 q11EdgeS005G007082P00LogH3_exact hBridge32
theorem q11EdgeS005G007082P00LogH1_exact : hsum (q11EdgeS005G007082P00LogY ^ 2) 1 5 = q11EdgeS005G007082P00LogH1 := by
  have hBridge1 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge8 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P00LogH1 = N3.frac (10222106984749464010652763981407524029732488632478405304124323788235066276154565134153732760862254707) (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065) := by simp only [q11EdgeS005G007082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P00LogH2 = N3.frac (1185652451625011018282644371107731305200215277019241144672721237189401630048) (5923593695261153104906785843465614365750333675480770896613230601507744971865) := by simp only [q11EdgeS005G007082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5923593695261153104906785843465614365750333675480770896613230601507744971865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5703513011637341550049 : Int) * (1185652451625011018282644371107731305200215277019241144672721237189401630048 : Int) * (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 : Int) = (6762384185122964007131502557387822423377866053704318264931331992629198480400550773617599574272352 : Int) * 5173554328381722906752481 * 5923593695261153104906785843465614365750333675480770896613230601507744971865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH2) = N3.frac (6762384185122964007131502557387822423377866053704318264931331992629198480400550773617599574272352) (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 + (6762384185122964007131502557387822423377866053704318264931331992629198480400550773617599574272352 : Int) * 3) * (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 : Int) = (10222106984749464010652763981407524029732488632478405304124323788235066276154565134153732760862254707 : Int) * 3 * 30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH2)) = N3.frac (10222106984749464010652763981407524029732488632478405304124323788235066276154565134153732760862254707) (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10222106984749464010652763981407524029732488632478405304124323788235066276154565134153732760862254707 : Int) * 30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 = (10222106984749464010652763981407524029732488632478405304124323788235066276154565134153732760862254707 : Int) * 30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH2)) = q11EdgeS005G007082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 1 4 q11EdgeS005G007082P00LogH2 q11EdgeS005G007082P00LogH1 q11EdgeS005G007082P00LogH2_exact hBridge32
theorem q11EdgeS005G007082P00LogH0_exact : hsum (q11EdgeS005G007082P00LogY ^ 2) 0 6 = q11EdgeS005G007082P00LogH0 := by
  have hBridge1 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge8 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P00LogH0 = N3.frac (158607222742675394216312193268758738155848585660752782351735695683539671505410238894484733719171491099805364366759134067748908) (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265) := by simp only [q11EdgeS005G007082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P00LogH1 = N3.frac (10222106984749464010652763981407524029732488632478405304124323788235066276154565134153732760862254707) (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065) := by simp only [q11EdgeS005G007082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5703513011637341550049 : Int) * (10222106984749464010652763981407524029732488632478405304124323788235066276154565134153732760862254707 : Int) * (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 : Int) = (58301920193867520070461214967541348241090827746611100896442551808825769008292582060113372105503892967837754433736426330643 : Int) * 5173554328381722906752481 * 30646033801693023139936897436550408621927332299274102957578177368727311233022493750140345483863947065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH1) = N3.frac (58301920193867520070461214967541348241090827746611100896442551808825769008292582060113372105503892967837754433736426330643) (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 + (58301920193867520070461214967541348241090827746611100896442551808825769008292582060113372105503892967837754433736426330643 : Int) * 1) * (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 : Int) = (158607222742675394216312193268758738155848585660752782351735695683539671505410238894484733719171491099805364366759134067748908 : Int) * 1 * 158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH1)) = N3.frac (158607222742675394216312193268758738155848585660752782351735695683539671505410238894484733719171491099805364366759134067748908) (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (158607222742675394216312193268758738155848585660752782351735695683539671505410238894484733719171491099805364366759134067748908 : Int) * 158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 = (158607222742675394216312193268758738155848585660752782351735695683539671505410238894484733719171491099805364366759134067748908 : Int) * 158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P00LogY ^ 2) * q11EdgeS005G007082P00LogH1)) = q11EdgeS005G007082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 0 5 q11EdgeS005G007082P00LogH1 q11EdgeS005G007082P00LogH0 q11EdgeS005G007082P00LogH1_exact hBridge32
theorem q11EdgeS005G007082P00LogP0_exact : (q11EdgeS005G007082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P00LogP0 := by
  have hBridge1 : q11EdgeS005G007082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082P00LogP1_exact : (q11EdgeS005G007082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P00LogP1 := by
  have hBridge1 : q11EdgeS005G007082P00LogP1 = N3.frac (5703513011637341550049) (5173554328381722906752481) := by simp only [q11EdgeS005G007082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge10 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5703513011637341550049 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 1 * 5173554328381722906752481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P00LogP0 * (q11EdgeS005G007082P00LogY ^ 2)) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5703513011637341550049 : Int) * 5173554328381722906752481 = (5703513011637341550049 : Int) * 5173554328381722906752481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P00LogP0 * (q11EdgeS005G007082P00LogY ^ 2)) = q11EdgeS005G007082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 0 q11EdgeS005G007082P00LogP0 q11EdgeS005G007082P00LogP1 q11EdgeS005G007082P00LogP0_exact hBridge19
theorem q11EdgeS005G007082P00LogP2_exact : (q11EdgeS005G007082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P00LogP2 := by
  have hBridge1 : q11EdgeS005G007082P00LogP2 = N3.frac (32530060673916457767716962626496861971902401) (26765664388717259976797789382115099304625799655361) := by simp only [q11EdgeS005G007082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P00LogP1 = N3.frac (5703513011637341550049) (5173554328381722906752481) := by simp only [q11EdgeS005G007082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge10 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge9.trans hBridge8
  have hInt11 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26765664388717259976797789382115099304625799655361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5703513011637341550049 : Int) * (5703513011637341550049 : Int) * (26765664388717259976797789382115099304625799655361 : Int) = (32530060673916457767716962626496861971902401 : Int) * 5173554328381722906752481 * 5173554328381722906752481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P00LogP1 * (q11EdgeS005G007082P00LogY ^ 2)) = N3.frac (32530060673916457767716962626496861971902401) (26765664388717259976797789382115099304625799655361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26765664388717259976797789382115099304625799655361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26765664388717259976797789382115099304625799655361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32530060673916457767716962626496861971902401 : Int) * 26765664388717259976797789382115099304625799655361 = (32530060673916457767716962626496861971902401 : Int) * 26765664388717259976797789382115099304625799655361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P00LogP1 * (q11EdgeS005G007082P00LogY ^ 2)) = q11EdgeS005G007082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 1 q11EdgeS005G007082P00LogP1 q11EdgeS005G007082P00LogP2 q11EdgeS005G007082P00LogP1_exact hBridge19
theorem q11EdgeS005G007082P00LogP3_exact : (q11EdgeS005G007082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P00LogP3 := by
  have hBridge1 : q11EdgeS005G007082P00LogP3 = N3.frac (185535624323034704498307644842833760959698172773646089938684767649) (138473618850260721932885902834261115043514293712537501479270325749531700641) := by simp only [q11EdgeS005G007082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P00LogP2 = N3.frac (32530060673916457767716962626496861971902401) (26765664388717259976797789382115099304625799655361) := by simp only [q11EdgeS005G007082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge10 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge9.trans hBridge8
  have hInt11 : (26765664388717259976797789382115099304625799655361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (138473618850260721932885902834261115043514293712537501479270325749531700641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32530060673916457767716962626496861971902401 : Int) * (5703513011637341550049 : Int) * (138473618850260721932885902834261115043514293712537501479270325749531700641 : Int) = (185535624323034704498307644842833760959698172773646089938684767649 : Int) * 26765664388717259976797789382115099304625799655361 * 5173554328381722906752481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P00LogP2 * (q11EdgeS005G007082P00LogY ^ 2)) = N3.frac (185535624323034704498307644842833760959698172773646089938684767649) (138473618850260721932885902834261115043514293712537501479270325749531700641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138473618850260721932885902834261115043514293712537501479270325749531700641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (138473618850260721932885902834261115043514293712537501479270325749531700641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (185535624323034704498307644842833760959698172773646089938684767649 : Int) * 138473618850260721932885902834261115043514293712537501479270325749531700641 = (185535624323034704498307644842833760959698172773646089938684767649 : Int) * 138473618850260721932885902834261115043514293712537501479270325749531700641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P00LogP2 * (q11EdgeS005G007082P00LogY ^ 2)) = q11EdgeS005G007082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 2 q11EdgeS005G007082P00LogP2 q11EdgeS005G007082P00LogP3 q11EdgeS005G007082P00LogP2_exact hBridge19
theorem q11EdgeS005G007082P00LogP4_exact : (q11EdgeS005G007082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P00LogP4 := by
  have hBridge1 : q11EdgeS005G007082P00LogP4 = N3.frac (1058204847448686066505989764702441473005100625247098807129313373092452794320799069564801) (716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321) := by simp only [q11EdgeS005G007082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P00LogP3 = N3.frac (185535624323034704498307644842833760959698172773646089938684767649) (138473618850260721932885902834261115043514293712537501479270325749531700641) := by simp only [q11EdgeS005G007082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge10 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge9.trans hBridge8
  have hInt11 : (138473618850260721932885902834261115043514293712537501479270325749531700641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (185535624323034704498307644842833760959698172773646089938684767649 : Int) * (5703513011637341550049 : Int) * (716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321 : Int) = (1058204847448686066505989764702441473005100625247098807129313373092452794320799069564801 : Int) * 138473618850260721932885902834261115043514293712537501479270325749531700641 * 5173554328381722906752481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P00LogP3 * (q11EdgeS005G007082P00LogY ^ 2)) = N3.frac (1058204847448686066505989764702441473005100625247098807129313373092452794320799069564801) (716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1058204847448686066505989764702441473005100625247098807129313373092452794320799069564801 : Int) * 716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321 = (1058204847448686066505989764702441473005100625247098807129313373092452794320799069564801 : Int) * 716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P00LogP3 * (q11EdgeS005G007082P00LogY ^ 2)) = q11EdgeS005G007082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 3 q11EdgeS005G007082P00LogP3 q11EdgeS005G007082P00LogP4 q11EdgeS005G007082P00LogP3_exact hBridge19
theorem q11EdgeS005G007082P00LogP5_exact : (q11EdgeS005G007082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P00LogP5 := by
  have hBridge1 : q11EdgeS005G007082P00LogP5 = N3.frac (6035485116401289052913635093028519702928979521120836759042823400305157295503792913695316074282518249190225249) (3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401) := by simp only [q11EdgeS005G007082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P00LogP4 = N3.frac (1058204847448686066505989764702441473005100625247098807129313373092452794320799069564801) (716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321) := by simp only [q11EdgeS005G007082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge10 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge9.trans hBridge8
  have hInt11 : (716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1058204847448686066505989764702441473005100625247098807129313373092452794320799069564801 : Int) * (5703513011637341550049 : Int) * (3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401 : Int) = (6035485116401289052913635093028519702928979521120836759042823400305157295503792913695316074282518249190225249 : Int) * 716400790169447294180343056958321240512586988814199809397931419009209872979746607146137946376040321 * 5173554328381722906752481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P00LogP4 * (q11EdgeS005G007082P00LogY ^ 2)) = N3.frac (6035485116401289052913635093028519702928979521120836759042823400305157295503792913695316074282518249190225249) (3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6035485116401289052913635093028519702928979521120836759042823400305157295503792913695316074282518249190225249 : Int) * 3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401 = (6035485116401289052913635093028519702928979521120836759042823400305157295503792913695316074282518249190225249 : Int) * 3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P00LogP4 * (q11EdgeS005G007082P00LogY ^ 2)) = q11EdgeS005G007082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 4 q11EdgeS005G007082P00LogP4 q11EdgeS005G007082P00LogP5 q11EdgeS005G007082P00LogP4_exact hBridge19
theorem q11EdgeS005G007082P00LogP6_exact : (q11EdgeS005G007082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P00LogP6 := by
  have hBridge1 : q11EdgeS005G007082P00LogP6 = N3.frac (34423467892938267049849651970080028889643248568893934571760747003655976588827312453435983433401060151395595728174242538257116987201) (19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881) := by simp only [q11EdgeS005G007082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P00LogP5 = N3.frac (6035485116401289052913635093028519702928979521120836759042823400305157295503792913695316074282518249190225249) (3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401) := by simp only [q11EdgeS005G007082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge10 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge9.trans hBridge8
  have hInt11 : (3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6035485116401289052913635093028519702928979521120836759042823400305157295503792913695316074282518249190225249 : Int) * (5703513011637341550049 : Int) * (19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881 : Int) = (34423467892938267049849651970080028889643248568893934571760747003655976588827312453435983433401060151395595728174242538257116987201 : Int) * 3706338408837230494197858671387326678619395983109235172097540982300201588643162381329406709411932168471526596132282022786401 * 5173554328381722906752481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P00LogP5 * (q11EdgeS005G007082P00LogY ^ 2)) = N3.frac (34423467892938267049849651970080028889643248568893934571760747003655976588827312453435983433401060151395595728174242538257116987201) (19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34423467892938267049849651970080028889643248568893934571760747003655976588827312453435983433401060151395595728174242538257116987201 : Int) * 19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881 = (34423467892938267049849651970080028889643248568893934571760747003655976588827312453435983433401060151395595728174242538257116987201 : Int) * 19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P00LogP5 * (q11EdgeS005G007082P00LogY ^ 2)) = q11EdgeS005G007082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00LogY ^ 2) 5 q11EdgeS005G007082P00LogP5 q11EdgeS005G007082P00LogP6 q11EdgeS005G007082P00LogP5_exact hBridge19
def q11EdgeS005G007082P00LogPositive : QI := ⟨((835164299571 : Rat) / 1099511627776), ((835164299573 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P00LogPositive_exact : logPos q11EdgeS005G007082P00LogArgument q11EdgeS005G007082P00LogK = q11EdgeS005G007082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082P00LogArgument q11EdgeS005G007082P00LogK q11EdgeS005G007082P00LogDown q11EdgeS005G007082P00LogUp q11EdgeS005G007082P00LogY q11EdgeS005G007082P00LogH0 q11EdgeS005G007082P00LogP6 q11EdgeS005G007082P00LogPositive
    q11EdgeS005G007082P00LogDown_exact q11EdgeS005G007082P00LogUp_exact q11EdgeS005G007082P00LogY_exact q11EdgeS005G007082P00LogH0_exact q11EdgeS005G007082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P00LogDown = N3.frac (1175033234033) (1099511627776) := by simp only [q11EdgeS005G007082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P00LogUp = N3.frac (587516617017) (549755813888) := by simp only [q11EdgeS005G007082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P00LogY = N3.frac (75521606257) (2274544861809) := by simp only [q11EdgeS005G007082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082P00LogH0 = N3.frac (158607222742675394216312193268758738155848585660752782351735695683539671505410238894484733719171491099805364366759134067748908) (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265) := by simp only [q11EdgeS005G007082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P00LogP6 = N3.frac (34423467892938267049849651970080028889643248568893934571760747003655976588827312453435983433401060151395595728174242538257116987201) (19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881) := by simp only [q11EdgeS005G007082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1175033234033 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2274544861809 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2274544861809 ≤ (75521606257 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G007082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (75521606257 : Int) * (158607222742675394216312193268758738155848585660752782351735695683539671505410238894484733719171491099805364366759134067748908 : Int) * (360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385 : Int) = (11978272225488626752766584546631283202134159187981707806985001689944257547470714507045583028836760563099080617042801462222807792317717356 : Int) * 2274544861809 * 158548920822481526696241732053791196807607494833006171250839253131730845736401946312424620347065987206837526612325397641418265 := by decide +kernel
  have hBridge21 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogH0) = N3.frac (11978272225488626752766584546631283202134159187981707806985001689944257547470714507045583028836760563099080617042801462222807792317717356) (360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (11978272225488626752766584546631283202134159187981707806985001689944257547470714507045583028836760563099080617042801462222807792317717356 : Int) * (360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385 : Int) = (23956544450977253505533169093262566404268318375963415613970003379888515094941429014091166057673521126198161234085602924445615584635434712 : Int) * 1 * 360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogH0)) = N3.frac (23956544450977253505533169093262566404268318375963415613970003379888515094941429014091166057673521126198161234085602924445615584635434712) (360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (43614268343360544445400557686142841808020649587856104054252684354400059542506027467539670856023742137452521067227795169455951781362793261484612463754209039543729 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (75521606257 : Int) * (34423467892938267049849651970080028889643248568893934571760747003655976588827312453435983433401060151395595728174242538257116987201 : Int) * (43614268343360544445400557686142841808020649587856104054252684354400059542506027467539670856023742137452521067227795169455951781362793261484612463754209039543729 : Int) = (2599715588210965234946662407132868286582822323618386464724035046418299203426226276475904987612889847120070989627126346463474248135380030516657 : Int) * 2274544861809 * 19174943117487281541620623555145504493045009435398729390466443861233083174950165636238461008005076749276045154716108560098705371827326915789639810881 := by decide +kernel
  have hBridge31 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) = N3.frac (2599715588210965234946662407132868286582822323618386464724035046418299203426226276475904987612889847120070989627126346463474248135380030516657) (43614268343360544445400557686142841808020649587856104054252684354400059542506027467539670856023742137452521067227795169455951781362793261484612463754209039543729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2274544861809 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (75521606257 : Int) * (75521606257 : Int) * (5173554328381722906752481 : Int) = (5703513011637341550049 : Int) * 2274544861809 * 2274544861809 := by decide +kernel
  have hBridge36 : (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) = N3.frac (5703513011637341550049) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G007082P00LogY ^ 2) = (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogY) := pow_two q11EdgeS005G007082P00LogY
  have hBridge38 : (q11EdgeS005G007082P00LogY ^ 2) = N3.frac (5703513011637341550049) (5173554328381722906752481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5173554328381722906752481 - (5703513011637341550049 : Int) * 1) * (5173554328381722906752481 : Int) = (5167850815370085565202432 : Int) * 1 * 5173554328381722906752481 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2)) = N3.frac (5167850815370085565202432) (5173554328381722906752481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (43614268343360544445400557686142841808020649587856104054252684354400059542506027467539670856023742137452521067227795169455951781362793261484612463754209039543729 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5173554328381722906752481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (43566186399845473758226029398444104776757450743920522538122284817781715517872005409908700529055437223944454173156029696971281163584805681717425206944683092082688 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5167850815370085565202432 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2599715588210965234946662407132868286582822323618386464724035046418299203426226276475904987612889847120070989627126346463474248135380030516657 : Int) * 5173554328381722906752481 * (43566186399845473758226029398444104776757450743920522538122284817781715517872005409908700529055437223944454173156029696971281163584805681717425206944683092082688 : Int) = (2599715588210965234946662407132868286582822323618386464724035046418299203426226276475904987612889847120070989627126346463474248135380030516657 : Int) * 43614268343360544445400557686142841808020649587856104054252684354400059542506027467539670856023742137452521067227795169455951781362793261484612463754209039543729 * (5167850815370085565202432 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) / ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2))) = N3.frac (2599715588210965234946662407132868286582822323618386464724035046418299203426226276475904987612889847120070989627126346463474248135380030516657) (43566186399845473758226029398444104776757450743920522538122284817781715517872005409908700529055437223944454173156029696971281163584805681717425206944683092082688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (43566186399845473758226029398444104776757450743920522538122284817781715517872005409908700529055437223944454173156029696971281163584805681717425206944683092082688 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (21783093199922736879113014699222052388378725371960261269061142408890857758936002704954350264527718611972227086578014848485640581792402840858712603472341546041344 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2599715588210965234946662407132868286582822323618386464724035046418299203426226276475904987612889847120070989627126346463474248135380030516657 : Int) * (21783093199922736879113014699222052388378725371960261269061142408890857758936002704954350264527718611972227086578014848485640581792402840858712603472341546041344 : Int) = (2599715588210965234946662407132868286582822323618386464724035046418299203426226276475904987612889847120070989627126346463474248135380030516657 : Int) * 1 * 43566186399845473758226029398444104776757450743920522538122284817781715517872005409908700529055437223944454173156029696971281163584805681717425206944683092082688 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) / ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2)))) = N3.frac (2599715588210965234946662407132868286582822323618386464724035046418299203426226276475904987612889847120070989627126346463474248135380030516657) (21783093199922736879113014699222052388378725371960261269061142408890857758936002704954350264527718611972227086578014848485640581792402840858712603472341546041344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G007082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G007082P00LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G007082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((587516617017 : Int) * 1099511627776 - (1175033234033 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G007082P00LogUp - q11EdgeS005G007082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1175033234033 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1175033234033 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1175033234033 : Int) = (1 : Int) * 1099511627776 * (1175033234033 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G007082P00LogUp - q11EdgeS005G007082P00LogDown) / q11EdgeS005G007082P00LogDown) = N3.frac (1) (1175033234033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (21783093199922736879113014699222052388378725371960261269061142408890857758936002704954350264527718611972227086578014848485640581792402840858712603472341546041344 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((23956544450977253505533169093262566404268318375963415613970003379888515094941429014091166057673521126198161234085602924445615584635434712 : Int) * 21783093199922736879113014699222052388378725371960261269061142408890857758936002704954350264527718611972227086578014848485640581792402840858712603472341546041344 - (2599715588210965234946662407132868286582822323618386464724035046418299203426226276475904987612889847120070989627126346463474248135380030516657 : Int) * 360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385) * (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 : Int) = (557117314984946241657216838549648980164225564745729212594914301397704704468237474629305448948710152554165001606975029335687591705802415275623553355858924949375183 : Int) * 360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385 * 21783093199922736879113014699222052388378725371960261269061142408890857758936002704954350264527718611972227086578014848485640581792402840858712603472341546041344 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) / ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2))))) = N3.frac (557117314984946241657216838549648980164225564745729212594914301397704704468237474629305448948710152554165001606975029335687591705802415275623553355858924949375183) (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G007082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((557117314984946241657216838549648980164225564745729212594914301397704704468237474629305448948710152554165001606975029335687591705802415275623553355858924949375183 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440) * (799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000 : Int) = (607508642636710802884672811770224491385629015162742342297707393099277694324403362685447500240950131669393498264977948130170463204558809702177926861755607591215945907084907461023 : Int) * 8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) / ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2))))) + ((q11EdgeS005G007082P00LogK : Rat) * L2.lo)) = N3.frac (607508642636710802884672811770224491385629015162742342297707393099277694324403362685447500240950131669393498264977948130170463204558809702177926861755607591215945907084907461023) (799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (21783093199922736879113014699222052388378725371960261269061142408890857758936002704954350264527718611972227086578014848485640581792402840858712603472341546041344 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((23956544450977253505533169093262566404268318375963415613970003379888515094941429014091166057673521126198161234085602924445615584635434712 : Int) * 21783093199922736879113014699222052388378725371960261269061142408890857758936002704954350264527718611972227086578014848485640581792402840858712603472341546041344 + (2599715588210965234946662407132868286582822323618386464724035046418299203426226276475904987612889847120070989627126346463474248135380030516657 : Int) * 360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385) * (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 : Int) = (557117314984946243658997841472092211073155618238037793263687490583862282305744460371395835586904385440611842068900211618142253718689702052498724420101548447201073 : Int) * 360626633202137326759758494753949303497300311294852703319784357689785506988487061816072495227046495489980423868347031494440682099193541385 * 21783093199922736879113014699222052388378725371960261269061142408890857758936002704954350264527718611972227086578014848485640581792402840858712603472341546041344 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) / ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2))))) = N3.frac (557117314984946243658997841472092211073155618238037793263687490583862282305744460371395835586904385440611842068900211618142253718689702052498724420101548447201073) (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1175033234033 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((557117314984946243658997841472092211073155618238037793263687490583862282305744460371395835586904385440611842068900211618142253718689702052498724420101548447201073 : Int) * 1175033234033 + (1 : Int) * 8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440) * (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 : Int) = (557117314992083480835844130461074613865827668633309959331767160837973504073142836712865522581424682711645455962126654751967746090466082273350805057033121134376753 : Int) * 8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 * 1175033234033 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) / ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2))))) + ((q11EdgeS005G007082P00LogUp - q11EdgeS005G007082P00LogDown) / q11EdgeS005G007082P00LogDown)) = N3.frac (557117314992083480835844130461074613865827668633309959331767160837973504073142836712865522581424682711645455962126654751967746090466082273350805057033121134376753) (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G007082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((557117314992083480835844130461074613865827668633309959331767160837973504073142836712865522581424682711645455962126654751967746090466082273350805057033121134376753 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440) * (799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000 : Int) = (607508642637391463054943138651003365534957305582013929374502844140353734610800715086320975684781088242773766286274906775217599684222296441755623025425601113739079600049161029217 : Int) * 8386490881970253698458510659200490169525809268204700588588539827422980237190361041407424851843171665609307428332535716666971623990075093730604352336851495225917440 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) / ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2))))) + ((q11EdgeS005G007082P00LogUp - q11EdgeS005G007082P00LogDown) / q11EdgeS005G007082P00LogDown)) + ((q11EdgeS005G007082P00LogK : Rat) * L2.hi)) = N3.frac (607508642637391463054943138651003365534957305582013929374502844140353734610800715086320975684781088242773766286274906775217599684222296441755623025425601113739079600049161029217) (799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (835164299571 : Int) * 799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000 ≤ (607508642636710802884672811770224491385629015162742342297707393099277694324403362685447500240950131669393498264977948130170463204558809702177926861755607591215945907084907461023 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (607508642636710802884672811770224491385629015162742342297707393099277694324403362685447500240950131669393498264977948130170463204558809702177926861755607591215945907084907461023 : Int) * 1099511627776 < ((835164299571 : Int)+1) * 799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) / ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2))))) + ((q11EdgeS005G007082P00LogK : Rat) * L2.lo))) = N3.frac (835164299571) 1099511627776 := root129_rdn_cert (835164299571 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((835164299573 : Int)-1) * 799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000 < (607508642637391463054943138651003365534957305582013929374502844140353734610800715086320975684781088242773766286274906775217599684222296441755623025425601113739079600049161029217 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (607508642637391463054943138651003365534957305582013929374502844140353734610800715086320975684781088242773766286274906775217599684222296441755623025425601113739079600049161029217 : Int) * 1099511627776 ≤ (835164299573 : Int) * 799798095891023034902430597229050652458744932957143839701513273947046302527462104931585774597470442353182547410253116289803659819610127804813800080952786944000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) / ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2))))) + ((q11EdgeS005G007082P00LogUp - q11EdgeS005G007082P00LogDown) / q11EdgeS005G007082P00LogDown)) + ((q11EdgeS005G007082P00LogK : Rat) * L2.hi))) = N3.frac (835164299573) 1099511627776 := root129_rup_cert (835164299573 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G007082P00LogPositive.lo = N3.frac (835164299571) (1099511627776) := by simp only [q11EdgeS005G007082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G007082P00LogPositive.hi = N3.frac (835164299573) (1099511627776) := by simp only [q11EdgeS005G007082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (835164299571 : Int) * 1099511627776 = (835164299571 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) / ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2))))) + ((q11EdgeS005G007082P00LogK : Rat) * L2.lo))) = q11EdgeS005G007082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (835164299573 : Int) * 1099511627776 = (835164299573 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P00LogY * q11EdgeS005G007082P00LogP6) / ((1 : Rat) - (q11EdgeS005G007082P00LogY ^ 2))))) + ((q11EdgeS005G007082P00LogUp - q11EdgeS005G007082P00LogDown) / q11EdgeS005G007082P00LogDown)) + ((q11EdgeS005G007082P00LogK : Rat) * L2.hi))) = q11EdgeS005G007082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G007082P00LogValue : QI := ⟨((835164299571 : Rat) / 1099511627776), ((835164299573 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P00LogValue_exact : logI q11EdgeS005G007082P00LogArgument = q11EdgeS005G007082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082P00LogArgument q11EdgeS005G007082P00LogK q11EdgeS005G007082P00LogPositive q11EdgeS005G007082P00LogValue q11EdgeS005G007082P00LogK_exact q11EdgeS005G007082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P00LogArgument = N3.frac (32579275553890806183594999031462434481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (32579275553890806183594999031462434481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P00LogPositive.lo = N3.frac (835164299571) (1099511627776) := by simp only [q11EdgeS005G007082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082P00LogPositive.hi = N3.frac (835164299573) (1099511627776) := by simp only [q11EdgeS005G007082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082P00LogValue.lo = N3.frac (835164299571) (1099511627776) := by simp only [q11EdgeS005G007082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082P00LogValue.hi = N3.frac (835164299573) (1099511627776) := by simp only [q11EdgeS005G007082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (835164299571 : Int) * 1099511627776 = (835164299571 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P00LogPositive.lo = q11EdgeS005G007082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (835164299573 : Int) * 1099511627776 = (835164299573 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082P00LogPositive.hi = q11EdgeS005G007082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082P00AtanMagnitude : Rat := ((3550744575520789191 : Rat) / 4468947137000000000)
def q11EdgeS005G007082P00AtanReduced : Rat := ((3550744575520789191 : Rat) / 4468947137000000000)
def q11EdgeS005G007082P00AtanRatio : Rat := ((796136891083156764 : Rat) / 28528022274562367573)
def q11EdgeS005G007082P00AtanDown : Rat := ((30684278097 : Rat) / 1099511627776)
def q11EdgeS005G007082P00AtanUp : Rat := ((15342139049 : Rat) / 549755813888)
def q11EdgeS005G007082P00AtanIndex : Nat := 3
theorem q11EdgeS005G007082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082P00AtanArgument = q11EdgeS005G007082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082P00AtanArgument = N3.frac (3550744575520789191) (4468947137000000000) := by simp only [q11EdgeS005G007082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4468947137000000000 ≤ (3550744575520789191 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P00AtanMagnitude = N3.frac (3550744575520789191) (4468947137000000000) := by simp only [q11EdgeS005G007082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3550744575520789191 : Int) * 4468947137000000000 = (3550744575520789191 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P00AtanArgument = q11EdgeS005G007082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082P00AtanMagnitude = q11EdgeS005G007082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G007082P00AtanMagnitude = N3.frac (3550744575520789191) (4468947137000000000) := by simp only [q11EdgeS005G007082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3550744575520789191 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P00AtanReduced = N3.frac (3550744575520789191) (4468947137000000000) := by simp only [q11EdgeS005G007082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3550744575520789191 : Int) * 4468947137000000000 = (3550744575520789191 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P00AtanMagnitude = q11EdgeS005G007082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P00AtanIndex_exact : atIdx q11EdgeS005G007082P00AtanReduced = q11EdgeS005G007082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G007082P00AtanReduced = N3.frac (3550744575520789191) (4468947137000000000) := by simp only [q11EdgeS005G007082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4468947137000000000 ≤ (3550744575520789191 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4468947137000000000 ≤ (3550744575520789191 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 4468947137000000000 ≤ (3550744575520789191 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G007082P00AtanIndex]
theorem q11EdgeS005G007082P00AtanRatio_exact : (q11EdgeS005G007082P00AtanReduced - (q11EdgeS005G007082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082P00AtanReduced * ((q11EdgeS005G007082P00AtanIndex : Rat) / 4)) = q11EdgeS005G007082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G007082P00AtanReduced = N3.frac (3550744575520789191) (4468947137000000000) := by simp only [q11EdgeS005G007082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G007082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G007082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G007082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3550744575520789191 : Int) * 4 - (3 : Int) * 4468947137000000000) * (4468947137000000000 : Int) = (199034222770789191 : Int) * 4468947137000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082P00AtanReduced - ((q11EdgeS005G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (199034222770789191) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3550744575520789191 : Int) * (3 : Int) * (17875788548000000000 : Int) = (10652233726562367573 : Int) * 4468947137000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P00AtanReduced * ((q11EdgeS005G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (10652233726562367573) (17875788548000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 17875788548000000000 + (10652233726562367573 : Int) * 1) * (17875788548000000000 : Int) = (28528022274562367573 : Int) * 1 * 17875788548000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082P00AtanReduced * ((q11EdgeS005G007082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28528022274562367573) (17875788548000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28528022274562367573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28528022274562367573 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (199034222770789191 : Int) * 17875788548000000000 * (28528022274562367573 : Int) = (796136891083156764 : Int) * 4468947137000000000 * (28528022274562367573 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082P00AtanReduced - ((q11EdgeS005G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P00AtanReduced * ((q11EdgeS005G007082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (796136891083156764) (28528022274562367573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082P00AtanRatio = N3.frac (796136891083156764) (28528022274562367573) := by simp only [q11EdgeS005G007082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (28528022274562367573 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (28528022274562367573 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (796136891083156764 : Int) * 28528022274562367573 = (796136891083156764 : Int) * 28528022274562367573 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082P00AtanReduced - ((q11EdgeS005G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P00AtanReduced * ((q11EdgeS005G007082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082P00AtanDown_exact : rdn q11EdgeS005G007082P00AtanRatio = q11EdgeS005G007082P00AtanDown := by
  have hBridge1 : q11EdgeS005G007082P00AtanRatio = N3.frac (796136891083156764) (28528022274562367573) := by simp only [q11EdgeS005G007082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (28528022274562367573 : Nat) := by decide +kernel
  have hInt3 : (30684278097 : Int) * 28528022274562367573 ≤ (796136891083156764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (796136891083156764 : Int) * 1099511627776 < ((30684278097 : Int)+1) * 28528022274562367573 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082P00AtanRatio) = N3.frac (30684278097) 1099511627776 := root129_rdn_cert (30684278097 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30684278097 : Int) * 1099511627776 = (30684278097 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082P00AtanRatio) = q11EdgeS005G007082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082P00AtanUp_exact : rup q11EdgeS005G007082P00AtanRatio = q11EdgeS005G007082P00AtanUp := by
  have hBridge1 : q11EdgeS005G007082P00AtanRatio = N3.frac (796136891083156764) (28528022274562367573) := by simp only [q11EdgeS005G007082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (28528022274562367573 : Nat) := by decide +kernel
  have hInt3 : ((30684278098 : Int)-1) * 28528022274562367573 < (796136891083156764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (796136891083156764 : Int) * 1099511627776 ≤ (30684278098 : Int) * 28528022274562367573 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082P00AtanRatio) = N3.frac (30684278098) 1099511627776 := root129_rup_cert (30684278098 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P00AtanUp = N3.frac (15342139049) (549755813888) := by simp only [q11EdgeS005G007082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30684278098 : Int) * 549755813888 = (15342139049 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082P00AtanRatio) = q11EdgeS005G007082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082P00AtanH0 : Rat := ((90355294032073490453999025926180188857430988070914981673664227459335755907996268240165135269220422492859911245606980511127 : Rat) / (35 * 2 ^ 400))
def q11EdgeS005G007082P00AtanH1 : Rat := ((74724631537655663544482252464524386048241800765878959391003560831002850521663771843833216455128411 : Rat) / (105 * 2 ^ 320))
def q11EdgeS005G007082P00AtanH2 : Rat := ((12361053417342008912013848926967293209492619811888035948101747068489872087 : Rat) / (35 * 2 ^ 240))
def q11EdgeS005G007082P00AtanH3 : Rat := ((1460616908501104329781578579309474961540001199541 : Rat) / (7 * 2 ^ 160))
def q11EdgeS005G007082P00AtanH4 : Rat := ((1208155481041810419663205 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G007082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P00AtanP1 : Rat := ((941524922334033941409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G007082P00AtanP2 : Rat := ((886469179376108645372501264209231244905281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G007082P00AtanP3 : Rat := ((834632825263605494922473300152274285808052369290704763308680929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G007082P00AtanP4 : Rat := ((785827605983751485297784402843976528408463873532050282943289179394981676418661688961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G007082P00AtanP5 : Rat := ((739876275691791442957131788106468419216708641326045552699356345149624659901276685412853621606591656086049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G007082P00AtanP6 : Rat := ((696611953007508222894821949939653331505522379619773919544236668533247255430548163917560151940058595297497803710413569928303041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G007082P00AtanH6_exact : hsum (-q11EdgeS005G007082P00AtanDown ^ 2) 6 0 = q11EdgeS005G007082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge8 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (-941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082P00AtanH5_exact : hsum (-q11EdgeS005G007082P00AtanDown ^ 2) 5 1 = q11EdgeS005G007082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge8 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (-941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-941524922334033941409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH6)) = q11EdgeS005G007082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P00AtanDown ^ 2) 5 0 q11EdgeS005G007082P00AtanH6 q11EdgeS005G007082P00AtanH5 q11EdgeS005G007082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_09014b6bf18428e8 : q11EdgeS005G007082P00AtanH4 = N3.frac (1208155481041810419663205) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanH4_exact : hsum (-q11EdgeS005G007082P00AtanDown ^ 2) 4 2 = q11EdgeS005G007082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge8 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (-941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P00AtanH4 = N3.frac (1208155481041810419663205) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09014b6bf18428e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-941524922334033941409 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-85593174757639449219 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH5) = N3.frac (-85593174757639449219) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-85593174757639449219 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208155481041810419663205 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH5)) = N3.frac (1208155481041810419663205) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208155481041810419663205 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208155481041810419663205 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH5)) = q11EdgeS005G007082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P00AtanDown ^ 2) 4 1 q11EdgeS005G007082P00AtanH5 q11EdgeS005G007082P00AtanH4 q11EdgeS005G007082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cad1a2e39b620337 : q11EdgeS005G007082P00AtanH3 = N3.frac (1460616908501104329781578579309474961540001199541) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanH3_exact : hsum (-q11EdgeS005G007082P00AtanDown ^ 2) 3 3 = q11EdgeS005G007082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge8 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (-941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P00AtanH3 = N3.frac (1460616908501104329781578579309474961540001199541) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cad1a2e39b620337
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P00AtanH4 = N3.frac (1208155481041810419663205) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09014b6bf18428e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-941524922334033941409 : Int) * (1208155481041810419663205 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-126389832828369774586607629544008302275906205 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH4) = N3.frac (-126389832828369774586607629544008302275906205) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-126389832828369774586607629544008302275906205 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1460616908501104329781578579309474961540001199541 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH4)) = N3.frac (1460616908501104329781578579309474961540001199541) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1460616908501104329781578579309474961540001199541 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1460616908501104329781578579309474961540001199541 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH4)) = q11EdgeS005G007082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P00AtanDown ^ 2) 3 2 q11EdgeS005G007082P00AtanH4 q11EdgeS005G007082P00AtanH3 q11EdgeS005G007082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f149bbe4e177f06a : q11EdgeS005G007082P00AtanH2 = N3.frac (12361053417342008912013848926967293209492619811888035948101747068489872087) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanH2_exact : hsum (-q11EdgeS005G007082P00AtanDown ^ 2) 2 4 = q11EdgeS005G007082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge8 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (-941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P00AtanH2 = N3.frac (12361053417342008912013848926967293209492619811888035948101747068489872087) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f149bbe4e177f06a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P00AtanH3 = N3.frac (1460616908501104329781578579309474961540001199541) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cad1a2e39b620337
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-941524922334033941409 : Int) * (1460616908501104329781578579309474961540001199541 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-1375207221336279013846715646627280259953493248259351749899268111693269 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH3) = N3.frac (-1375207221336279013846715646627280259953493248259351749899268111693269) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-1375207221336279013846715646627280259953493248259351749899268111693269 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12361053417342008912013848926967293209492619811888035948101747068489872087 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH3)) = N3.frac (12361053417342008912013848926967293209492619811888035948101747068489872087) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12361053417342008912013848926967293209492619811888035948101747068489872087 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12361053417342008912013848926967293209492619811888035948101747068489872087 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH3)) = q11EdgeS005G007082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P00AtanDown ^ 2) 2 3 q11EdgeS005G007082P00AtanH3 q11EdgeS005G007082P00AtanH2 q11EdgeS005G007082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_09ed2968573b0acc : q11EdgeS005G007082P00AtanH1 = N3.frac (74724631537655663544482252464524386048241800765878959391003560831002850521663771843833216455128411) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanH1_exact : hsum (-q11EdgeS005G007082P00AtanDown ^ 2) 1 5 = q11EdgeS005G007082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge8 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (-941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P00AtanH1 = N3.frac (74724631537655663544482252464524386048241800765878959391003560831002850521663771843833216455128411) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09ed2968573b0acc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P00AtanH2 = N3.frac (12361053417342008912013848926967293209492619811888035948101747068489872087) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f149bbe4e177f06a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-941524922334033941409 : Int) * (12361053417342008912013848926967293209492619811888035948101747068489872087 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-11638239858729779781169083803312654284285838867962519047631814258279960219549135656818862550583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH2) = N3.frac (-11638239858729779781169083803312654284285838867962519047631814258279960219549135656818862550583) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-11638239858729779781169083803312654284285838867962519047631814258279960219549135656818862550583 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74724631537655663544482252464524386048241800765878959391003560831002850521663771843833216455128411 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH2)) = N3.frac (74724631537655663544482252464524386048241800765878959391003560831002850521663771843833216455128411) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74724631537655663544482252464524386048241800765878959391003560831002850521663771843833216455128411 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74724631537655663544482252464524386048241800765878959391003560831002850521663771843833216455128411 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH2)) = q11EdgeS005G007082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P00AtanDown ^ 2) 1 4 q11EdgeS005G007082P00AtanH2 q11EdgeS005G007082P00AtanH1 q11EdgeS005G007082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_329f6bf3b9118163 : q11EdgeS005G007082P00AtanH0 = N3.frac (90355294032073490453999025926180188857430988070914981673664227459335755907996268240165135269220422492859911245606980511127) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanH0_exact : hsum (-q11EdgeS005G007082P00AtanDown ^ 2) 0 6 = q11EdgeS005G007082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge8 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (-941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P00AtanH0 = N3.frac (90355294032073490453999025926180188857430988070914981673664227459335755907996268240165135269220422492859911245606980511127) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_329f6bf3b9118163
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P00AtanH1 = N3.frac (74724631537655663544482252464524386048241800765878959391003560831002850521663771843833216455128411) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09ed2968573b0acc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-941524922334033941409 : Int) * (74724631537655663544482252464524386048241800765878959391003560831002850521663771843833216455128411 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-23451700968310183958145093925226744108714678107841275408850019586910862593173571872452095584401607396699773439181757033 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH1) = N3.frac (-23451700968310183958145093925226744108714678107841275408850019586910862593173571872452095584401607396699773439181757033) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-23451700968310183958145093925226744108714678107841275408850019586910862593173571872452095584401607396699773439181757033 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90355294032073490453999025926180188857430988070914981673664227459335755907996268240165135269220422492859911245606980511127 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH1)) = N3.frac (90355294032073490453999025926180188857430988070914981673664227459335755907996268240165135269220422492859911245606980511127) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90355294032073490453999025926180188857430988070914981673664227459335755907996268240165135269220422492859911245606980511127 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90355294032073490453999025926180188857430988070914981673664227459335755907996268240165135269220422492859911245606980511127 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P00AtanDown ^ 2)) * q11EdgeS005G007082P00AtanH1)) = q11EdgeS005G007082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P00AtanDown ^ 2) 0 5 q11EdgeS005G007082P00AtanH1 q11EdgeS005G007082P00AtanH0 q11EdgeS005G007082P00AtanH1_exact hBridge33
theorem q11EdgeS005G007082P00AtanP0_exact : (q11EdgeS005G007082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G007082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_de43660fb3d3a6f6 : q11EdgeS005G007082P00AtanP1 = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanP1_exact : (q11EdgeS005G007082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G007082P00AtanP1 = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de43660fb3d3a6f6
  have hBridge2 : q11EdgeS005G007082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge10 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (941524922334033941409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P00AtanP0 * (q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (941524922334033941409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (941524922334033941409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P00AtanP0 * (q11EdgeS005G007082P00AtanDown ^ 2)) = q11EdgeS005G007082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00AtanDown ^ 2) 0 q11EdgeS005G007082P00AtanP0 q11EdgeS005G007082P00AtanP1 q11EdgeS005G007082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8f1885e2a61304b6 : q11EdgeS005G007082P00AtanP2 = N3.frac (886469179376108645372501264209231244905281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanP2_exact : (q11EdgeS005G007082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G007082P00AtanP2 = N3.frac (886469179376108645372501264209231244905281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f1885e2a61304b6
  have hBridge2 : q11EdgeS005G007082P00AtanP1 = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de43660fb3d3a6f6
  have hBridge3 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge10 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (941524922334033941409 : Int) * (941524922334033941409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (886469179376108645372501264209231244905281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P00AtanP1 * (q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (886469179376108645372501264209231244905281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (886469179376108645372501264209231244905281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (886469179376108645372501264209231244905281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P00AtanP1 * (q11EdgeS005G007082P00AtanDown ^ 2)) = q11EdgeS005G007082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00AtanDown ^ 2) 1 q11EdgeS005G007082P00AtanP1 q11EdgeS005G007082P00AtanP2 q11EdgeS005G007082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c836ef60491f539 : q11EdgeS005G007082P00AtanP3 = N3.frac (834632825263605494922473300152274285808052369290704763308680929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanP3_exact : (q11EdgeS005G007082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G007082P00AtanP3 = N3.frac (834632825263605494922473300152274285808052369290704763308680929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c836ef60491f539
  have hBridge2 : q11EdgeS005G007082P00AtanP2 = N3.frac (886469179376108645372501264209231244905281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f1885e2a61304b6
  have hBridge3 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge10 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (886469179376108645372501264209231244905281 : Int) * (941524922334033941409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (834632825263605494922473300152274285808052369290704763308680929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P00AtanP2 * (q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (834632825263605494922473300152274285808052369290704763308680929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (834632825263605494922473300152274285808052369290704763308680929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (834632825263605494922473300152274285808052369290704763308680929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P00AtanP2 * (q11EdgeS005G007082P00AtanDown ^ 2)) = q11EdgeS005G007082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00AtanDown ^ 2) 2 q11EdgeS005G007082P00AtanP2 q11EdgeS005G007082P00AtanP3 q11EdgeS005G007082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_659ceabbf2076713 : q11EdgeS005G007082P00AtanP4 = N3.frac (785827605983751485297784402843976528408463873532050282943289179394981676418661688961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanP4_exact : (q11EdgeS005G007082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G007082P00AtanP4 = N3.frac (785827605983751485297784402843976528408463873532050282943289179394981676418661688961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_659ceabbf2076713
  have hBridge2 : q11EdgeS005G007082P00AtanP3 = N3.frac (834632825263605494922473300152274285808052369290704763308680929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c836ef60491f539
  have hBridge3 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge10 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (834632825263605494922473300152274285808052369290704763308680929 : Int) * (941524922334033941409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (785827605983751485297784402843976528408463873532050282943289179394981676418661688961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P00AtanP3 * (q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (785827605983751485297784402843976528408463873532050282943289179394981676418661688961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (785827605983751485297784402843976528408463873532050282943289179394981676418661688961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (785827605983751485297784402843976528408463873532050282943289179394981676418661688961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P00AtanP3 * (q11EdgeS005G007082P00AtanDown ^ 2)) = q11EdgeS005G007082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00AtanDown ^ 2) 3 q11EdgeS005G007082P00AtanP3 q11EdgeS005G007082P00AtanP4 q11EdgeS005G007082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_52106613f7d1e30d : q11EdgeS005G007082P00AtanP5 = N3.frac (739876275691791442957131788106468419216708641326045552699356345149624659901276685412853621606591656086049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanP5_exact : (q11EdgeS005G007082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G007082P00AtanP5 = N3.frac (739876275691791442957131788106468419216708641326045552699356345149624659901276685412853621606591656086049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_52106613f7d1e30d
  have hBridge2 : q11EdgeS005G007082P00AtanP4 = N3.frac (785827605983751485297784402843976528408463873532050282943289179394981676418661688961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_659ceabbf2076713
  have hBridge3 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge10 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (785827605983751485297784402843976528408463873532050282943289179394981676418661688961 : Int) * (941524922334033941409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (739876275691791442957131788106468419216708641326045552699356345149624659901276685412853621606591656086049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P00AtanP4 * (q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (739876275691791442957131788106468419216708641326045552699356345149624659901276685412853621606591656086049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (739876275691791442957131788106468419216708641326045552699356345149624659901276685412853621606591656086049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (739876275691791442957131788106468419216708641326045552699356345149624659901276685412853621606591656086049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P00AtanP4 * (q11EdgeS005G007082P00AtanDown ^ 2)) = q11EdgeS005G007082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00AtanDown ^ 2) 4 q11EdgeS005G007082P00AtanP4 q11EdgeS005G007082P00AtanP5 q11EdgeS005G007082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_93b58e7eb5f4a06a : q11EdgeS005G007082P00AtanP6 = N3.frac (696611953007508222894821949939653331505522379619773919544236668533247255430548163917560151940058595297497803710413569928303041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanP6_exact : (q11EdgeS005G007082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G007082P00AtanP6 = N3.frac (696611953007508222894821949939653331505522379619773919544236668533247255430548163917560151940058595297497803710413569928303041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93b58e7eb5f4a06a
  have hBridge2 : q11EdgeS005G007082P00AtanP5 = N3.frac (739876275691791442957131788106468419216708641326045552699356345149624659901276685412853621606591656086049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_52106613f7d1e30d
  have hBridge3 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30684278097 : Int) * (30684278097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (941524922334033941409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P00AtanDown ^ 2) = (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanDown) := pow_two q11EdgeS005G007082P00AtanDown
  have hBridge10 : (q11EdgeS005G007082P00AtanDown ^ 2) = N3.frac (941524922334033941409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (739876275691791442957131788106468419216708641326045552699356345149624659901276685412853621606591656086049 : Int) * (941524922334033941409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (696611953007508222894821949939653331505522379619773919544236668533247255430548163917560151940058595297497803710413569928303041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P00AtanP5 * (q11EdgeS005G007082P00AtanDown ^ 2)) = N3.frac (696611953007508222894821949939653331505522379619773919544236668533247255430548163917560151940058595297497803710413569928303041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696611953007508222894821949939653331505522379619773919544236668533247255430548163917560151940058595297497803710413569928303041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (696611953007508222894821949939653331505522379619773919544236668533247255430548163917560151940058595297497803710413569928303041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P00AtanP5 * (q11EdgeS005G007082P00AtanDown ^ 2)) = q11EdgeS005G007082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P00AtanDown ^ 2) 5 q11EdgeS005G007082P00AtanP5 q11EdgeS005G007082P00AtanP6 q11EdgeS005G007082P00AtanP5_exact hBridge19
def q11EdgeS005G007082P00AtanSeries : QI := ⟨((43572504067486189858654509632623849984637085527786545821124829070192662074832145140829869633101343485161863945465300355811754892296364531651562214095503637677 : Rat) / (455 * 2 ^ 520)), ((43572504068906585450544538540326844173015304733429527439455549570959302856191103582152990741582588095211693760212824850352846839724586751005020864203301176147 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS005G007082P00AtanShifted : QI := ⟨((99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741 : Rat) / (43392181396484375 * 2 ^ 520)), ((99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS005G007082P00AtanPositive : QI := ⟨((99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741 : Rat) / (43392181396484375 * 2 ^ 520)), ((99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS005G007082P00AtanValue : QI := ⟨((738213267669 : Rat) / 1099511627776), ((738213267671 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e343a20b80ce66f0 : q11EdgeS005G007082P00AtanSeries.lo = N3.frac (43572504067486189858654509632623849984637085527786545821124829070192662074832145140829869633101343485161863945465300355811754892296364531651562214095503637677) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_567fe4f9e1004431 : q11EdgeS005G007082P00AtanSeries.hi = N3.frac (43572504068906585450544538540326844173015304733429527439455549570959302856191103582152990741582588095211693760212824850352846839724586751005020864203301176147) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanSeries_exact : atser q11EdgeS005G007082P00AtanRatio = q11EdgeS005G007082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082P00AtanRatio q11EdgeS005G007082P00AtanDown q11EdgeS005G007082P00AtanUp q11EdgeS005G007082P00AtanH0 q11EdgeS005G007082P00AtanP6 q11EdgeS005G007082P00AtanSeries
    q11EdgeS005G007082P00AtanDown_exact q11EdgeS005G007082P00AtanUp_exact q11EdgeS005G007082P00AtanH0_exact q11EdgeS005G007082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P00AtanDown = N3.frac (30684278097) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P00AtanUp = N3.frac (15342139049) (549755813888) := by simp only [q11EdgeS005G007082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P00AtanH0 = N3.frac (90355294032073490453999025926180188857430988070914981673664227459335755907996268240165135269220422492859911245606980511127) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_329f6bf3b9118163
  have hBridge7 : q11EdgeS005G007082P00AtanP6 = N3.frac (696611953007508222894821949939653331505522379619773919544236668533247255430548163917560151940058595297497803710413569928303041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93b58e7eb5f4a06a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30684278097 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G007082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (30684278097 : Int) * (90355294032073490453999025926180188857430988070914981673664227459335755907996268240165135269220422492859911245606980511127 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (2772486969616347418631980897286025907833393122953444854918371656362922093176668240719435795804382408162747513522942259567880070885319 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanH0) = N3.frac (2772486969616347418631980897286025907833393122953444854918371656362922093176668240719435795804382408162747513522942259567880070885319) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30684278097 : Int) * (696611953007508222894821949939653331505522379619773919544236668533247255430548163917560151940058595297497803710413569928303041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21375034891776677840318979093248135191687980387510348067563061430858967876092933330799156683854332012583599057297048434562606861334792977 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanP6) = N3.frac (21375034891776677840318979093248135191687980387510348067563061430858967876092933330799156683854332012583599057297048434562606861334792977) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (21375034891776677840318979093248135191687980387510348067563061430858967876092933330799156683854332012583599057297048434562606861334792977 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21375034891776677840318979093248135191687980387510348067563061430858967876092933330799156683854332012583599057297048434562606861334792977 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanP6) / (13 : Rat)) = N3.frac (21375034891776677840318979093248135191687980387510348067563061430858967876092933330799156683854332012583599057297048434562606861334792977) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((2772486969616347418631980897286025907833393122953444854918371656362922093176668240719435795804382408162747513522942259567880070885319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21375034891776677840318979093248135191687980387510348067563061430858967876092933330799156683854332012583599057297048434562606861334792977 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (43572504067486189858654509632623849984637085527786545821124829070192662074832145140829869633101343485161863945465300355811754892296364531651562214095503637677 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanH0) - ((q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanP6) / (13 : Rat))) = N3.frac (43572504067486189858654509632623849984637085527786545821124829070192662074832145140829869633101343485161863945465300355811754892296364531651562214095503637677) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((2772486969616347418631980897286025907833393122953444854918371656362922093176668240719435795804382408162747513522942259567880070885319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21375034891776677840318979093248135191687980387510348067563061430858967876092933330799156683854332012583599057297048434562606861334792977 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (43572504067486189860150762075048217433459414064313915284542987697318386439561559440989997384427848818317804913335103596692606826307157922070944694388939146067 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanH0) + ((q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanP6) / (13 : Rat))) = N3.frac (43572504067486189860150762075048217433459414064313915284542987697318386439561559440989997384427848818317804913335103596692606826307157922070944694388939146067) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((15342139049 : Int) * 1099511627776 - (30684278097 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G007082P00AtanUp - q11EdgeS005G007082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((43572504067486189860150762075048217433459414064313915284542987697318386439561559440989997384427848818317804913335103596692606826307157922070944694388939146067 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (43572504068906585450544538540326844173015304733429527439455549570959302856191103582152990741582588095211693760212824850352846839724586751005020864203301176147 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanH0) + ((q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P00AtanUp - q11EdgeS005G007082P00AtanDown)) = N3.frac (43572504068906585450544538540326844173015304733429527439455549570959302856191103582152990741582588095211693760212824850352846839724586751005020864203301176147) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G007082P00AtanSeries.lo = N3.frac (43572504067486189858654509632623849984637085527786545821124829070192662074832145140829869633101343485161863945465300355811754892296364531651562214095503637677) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e343a20b80ce66f0
  have hBridge52 : q11EdgeS005G007082P00AtanSeries.hi = N3.frac (43572504068906585450544538540326844173015304733429527439455549570959302856191103582152990741582588095211693760212824850352846839724586751005020864203301176147) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_567fe4f9e1004431
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (43572504067486189858654509632623849984637085527786545821124829070192662074832145140829869633101343485161863945465300355811754892296364531651562214095503637677 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (43572504067486189858654509632623849984637085527786545821124829070192662074832145140829869633101343485161863945465300355811754892296364531651562214095503637677 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanH0) - ((q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanP6) / (13 : Rat))) = q11EdgeS005G007082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (43572504068906585450544538540326844173015304733429527439455549570959302856191103582152990741582588095211693760212824850352846839724586751005020864203301176147 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (43572504068906585450544538540326844173015304733429527439455549570959302856191103582152990741582588095211693760212824850352846839724586751005020864203301176147 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanH0) + ((q11EdgeS005G007082P00AtanDown * q11EdgeS005G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P00AtanUp - q11EdgeS005G007082P00AtanDown)) = q11EdgeS005G007082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_22bc6ba674650093 : q11EdgeS005G007082P00AtanShifted.lo = N3.frac (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39a4768d50a76c4c : q11EdgeS005G007082P00AtanShifted.hi = N3.frac (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanShifted_exact : atanS q11EdgeS005G007082P00AtanReduced = q11EdgeS005G007082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082P00AtanReduced q11EdgeS005G007082P00AtanRatio q11EdgeS005G007082P00AtanIndex q11EdgeS005G007082P00AtanSeries q11EdgeS005G007082P00AtanShifted
    q11EdgeS005G007082P00AtanIndex_exact q11EdgeS005G007082P00AtanRatio_exact q11EdgeS005G007082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P00AtanSeries.lo = N3.frac (43572504067486189858654509632623849984637085527786545821124829070192662074832145140829869633101343485161863945465300355811754892296364531651562214095503637677) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e343a20b80ce66f0
  have hBridge9 : q11EdgeS005G007082P00AtanSeries.hi = N3.frac (43572504068906585450544538540326844173015304733429527439455549570959302856191103582152990741582588095211693760212824850352846839724586751005020864203301176147) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_567fe4f9e1004431
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((643501108793284386802 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (43572504067486189858654509632623849984637085527786545821124829070192662074832145140829869633101343485161863945465300355811754892296364531651562214095503637677 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G007082P00AtanSeries.lo) = N3.frac (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((643501108793284386803 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (43572504068906585450544538540326844173015304733429527439455549570959302856191103582152990741582588095211693760212824850352846839724586751005020864203301176147 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G007082P00AtanSeries.hi) = N3.frac (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082P00AtanShifted.lo = N3.frac (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22bc6ba674650093
  have hBridge21 : q11EdgeS005G007082P00AtanShifted.hi = N3.frac (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39a4768d50a76c4c
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G007082P00AtanSeries.lo) = q11EdgeS005G007082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G007082P00AtanSeries.hi) = q11EdgeS005G007082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_85cc955bb67bff1e : q11EdgeS005G007082P00AtanPositive.lo = N3.frac (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6a3a1be590584c7 : q11EdgeS005G007082P00AtanPositive.hi = N3.frac (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P00AtanPositive_exact : atanP q11EdgeS005G007082P00AtanMagnitude = q11EdgeS005G007082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082P00AtanMagnitude q11EdgeS005G007082P00AtanReduced q11EdgeS005G007082P00AtanShifted q11EdgeS005G007082P00AtanPositive
    q11EdgeS005G007082P00AtanReduced_exact q11EdgeS005G007082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P00AtanMagnitude = N3.frac (3550744575520789191) (4468947137000000000) := by simp only [q11EdgeS005G007082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3550744575520789191 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P00AtanShifted.lo = N3.frac (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22bc6ba674650093
  have hBridge10 : q11EdgeS005G007082P00AtanShifted.hi = N3.frac (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39a4768d50a76c4c
  have hBridge11 : q11EdgeS005G007082P00AtanPositive.lo = N3.frac (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85cc955bb67bff1e
  have hBridge12 : q11EdgeS005G007082P00AtanPositive.hi = N3.frac (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6a3a1be590584c7
  have hInt13 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt14 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt15 : (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G007082P00AtanShifted.lo = q11EdgeS005G007082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt19 : (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G007082P00AtanShifted.hi = q11EdgeS005G007082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G007082P00AtanValue_exact : atanI q11EdgeS005G007082P00AtanArgument = q11EdgeS005G007082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082P00AtanArgument q11EdgeS005G007082P00AtanMagnitude q11EdgeS005G007082P00AtanPositive q11EdgeS005G007082P00AtanValue
    q11EdgeS005G007082P00AtanMagnitude_exact q11EdgeS005G007082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P00AtanArgument = N3.frac (3550744575520789191) (4468947137000000000) := by simp only [q11EdgeS005G007082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4468947137000000000 ≤ (3550744575520789191 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P00AtanPositive.lo = N3.frac (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85cc955bb67bff1e
  have hBridge10 : q11EdgeS005G007082P00AtanPositive.hi = N3.frac (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6a3a1be590584c7
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (738213267669 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63447564333936680450809734166950734560965098500672920164012978220649573416973240173322700350084411442141743944815391179021045654102622968820976428164436486381610000518742016 rfl
  have hInt13 : (99997984902175261878959813335016484443536034343928473337353222436831698654191097987804707368250684785434485943553227991247599597714753086252834250013639805750527728820435741 : Int) * 1099511627776 < ((738213267669 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 85491708325337774634790397038705026864892114594286527757476779027724514319439452073866088850744227708223600182988592051898339518735162415105471577152171513618389999481257983 rfl
  have hBridge14 : (rdn q11EdgeS005G007082P00AtanPositive.lo) = N3.frac (738213267669) 1099511627776 := root129_rdn_cert (738213267669 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((738213267671 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63447564654590582678939434702886532992507134410845805329901098812568109180514739807259024451629888048828051456060532081811375251826844218857912101399610438965101964845645823 rfl
  have hInt17 : (99997984902310721358620970025173679334372425949060957637514538071706923984734253550995914508477450547945521112486906180124555284118960708261816326885295563171769545478096099 : Int) * 1099511627776 ≤ (738213267671 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 85491708004683872406660696502769228433350078684113642591588658435805978555897952439929764749198751101537292671743451149108009921010941165068535903916997561034898035154354176 rfl
  have hBridge18 : (rup q11EdgeS005G007082P00AtanPositive.hi) = N3.frac (738213267671) 1099511627776 := root129_rup_cert (738213267671 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082P00AtanValue.lo = N3.frac (738213267669) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082P00AtanValue.hi = N3.frac (738213267671) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (738213267669 : Int) * 1099511627776 = (738213267669 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082P00AtanPositive.lo) = q11EdgeS005G007082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (738213267671 : Int) * 1099511627776 = (738213267671 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082P00AtanPositive.hi) = q11EdgeS005G007082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082P00 : EV := ⟨⟨((112402248379 : Rat) / 549755813888), ((112402248381 : Rat) / 549755813888)⟩, ⟨((835164299571 : Rat) / 2199023255552), ((835164299573 : Rat) / 2199023255552)⟩, ⟨((738213267669 : Rat) / 1099511627776), ((738213267671 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082P00AtU_exact : edge q11EdgeS005G007082P00U q11EdgeS005G007082Y = q11EdgeS005G007082P00 := by
  refine q11Edge082_exact q11EdgeS005G007082P00U q11EdgeS005G007082Y q11EdgeS005G007082P00LogArgument q11EdgeS005G007082P00AtanArgument q11EdgeS005G007082P00LogValue q11EdgeS005G007082P00AtanValue q11EdgeS005G007082P00
    q11EdgeS005G007082P00LogArgument_exact q11EdgeS005G007082P00AtanArgument_exact q11EdgeS005G007082P00LogValue_exact q11EdgeS005G007082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P00U = N3.frac (3550744575520789191) (3904186467964045000) := by simp only [q11EdgeS005G007082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (3904186467964045000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 3904186467964045000 ≤ (3550744575520789191 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082P00LogValue.lo = N3.frac (835164299571) (1099511627776) := by simp only [q11EdgeS005G007082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082P00LogValue.hi = N3.frac (835164299573) (1099511627776) := by simp only [q11EdgeS005G007082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (835164299571 : Int) * (2199023255552 : Int) = (835164299571 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.lo) = N3.frac (835164299571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (835164299573 : Int) * (2199023255552 : Int) = (835164299573 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.hi) = N3.frac (835164299573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082P00AtanValue.lo = N3.frac (738213267669) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082P00AtanValue.hi = N3.frac (738213267671) (1099511627776) := by simp only [q11EdgeS005G007082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((835164299571 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1363858955981 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1363858955981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3550744575520789191 : Int) * (-1363858955981 : Int) * (8585396837064358389182627840000 : Int) = (-4842714789724982555398449601371 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.lo) - (1 : Rat))) = N3.frac (-4842714789724982555398449601371) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (738213267669 : Int) * (13414682557913059983097856 : Int) = (10309487715764975667665625 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082P00AtanValue.lo) = N3.frac (10309487715764975667665625) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-4842714789724982555398449601371 : Int) * 13414682557913059983097856 + (10309487715764975667665625 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (1755357348364601871907550398629 : Int) * 8585396837064358389182627840000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P00AtanValue.lo)) = N3.frac (1755357348364601871907550398629) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((835164299573 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1363858955979 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1363858955979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3550744575520789191 : Int) * (-1363858955979 : Int) * (8585396837064358389182627840000 : Int) = (-4842714789717881066247408022989 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.hi) - (1 : Rat))) = N3.frac (-4842714789717881066247408022989) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (738213267671 : Int) * (13414682557913059983097856 : Int) = (10309487715792906587271875 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082P00AtanValue.hi) = N3.frac (10309487715792906587271875) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-4842714789717881066247408022989 : Int) * 13414682557913059983097856 + (10309487715792906587271875 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (1755357348389579149606591977011 : Int) * 8585396837064358389182627840000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P00AtanValue.hi)) = N3.frac (1755357348389579149606591977011) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt79 : (224804496758 : Int) * 8585396837064358389182627840000 ≤ (1755357348364601871907550398629 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1755357348364601871907550398629 : Int) * 1099511627776 < ((224804496758 : Int)+1) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P00AtanValue.lo))) = N3.frac (224804496758) 1099511627776 := root129_rdn_cert (224804496758 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt83 : ((224804496762 : Int)-1) * 8585396837064358389182627840000 < (1755357348389579149606591977011 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1755357348389579149606591977011 : Int) * 1099511627776 ≤ (224804496762 : Int) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P00AtanValue.hi))) = N3.frac (224804496762) 1099511627776 := root129_rup_cert (224804496762 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082P00.g.lo = N3.frac (112402248379) (549755813888) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (224804496758 : Int) * 549755813888 = (112402248379 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P00AtanValue.lo))) = q11EdgeS005G007082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082P00.g.hi = N3.frac (112402248381) (549755813888) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (224804496762 : Int) * 549755813888 = (112402248381 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P00AtanValue.hi))) = q11EdgeS005G007082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082P00.l.lo = N3.frac (835164299571) (2199023255552) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (835164299571 : Int) * 2199023255552 = (835164299571 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.lo) = q11EdgeS005G007082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082P00.l.hi = N3.frac (835164299573) (2199023255552) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (835164299573 : Int) * 2199023255552 = (835164299573 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P00LogValue.hi) = q11EdgeS005G007082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082P00.a.lo = N3.frac (738213267669) (1099511627776) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (738213267669 : Int) * 1099511627776 = (738213267669 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082P00AtanValue.lo = q11EdgeS005G007082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082P00.a.hi = N3.frac (738213267671) (1099511627776) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (738213267671 : Int) * 1099511627776 = (738213267671 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082P00AtanValue.hi = q11EdgeS005G007082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082P00_exact : edge (q11EdgeS005G007082X - pinnedEdge 0) q11EdgeS005G007082Y = q11EdgeS005G007082P00 := by
  rw [q11EdgeS005G007082P00U_exact]
  exact q11EdgeS005G007082P00AtU_exact

end Li2Lean.P0.Q11Data
end
