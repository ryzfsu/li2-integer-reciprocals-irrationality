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

def q11EdgeS005G007082P04U : Rat := ((1598651341538766691 : Rat) / 3904186467964045000)
def q11EdgeS005G007082P04LogArgument : Rat := ((22527174625104195236396834809331089481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082P04AtanArgument : Rat := ((1598651341538766691 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082P04U_exact : q11EdgeS005G007082X - pinnedEdge 4 = q11EdgeS005G007082P04U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 32 - (24 : Int) * 3904186467964045000) * (3904186467964045000 : Int) = (1598651341538766691 : Int) * 3904186467964045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X - pinnedEdge 4) = N3.frac (1598651341538766691) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082P04U = N3.frac (1598651341538766691) (3904186467964045000) := by simp only [q11EdgeS005G007082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1598651341538766691 : Int) * 3904186467964045000 = (1598651341538766691 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X - pinnedEdge 4) = q11EdgeS005G007082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082P04LogArgument_exact : q11EdgeS005G007082P04U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082P04LogArgument := by
  have hBridge1 : q11EdgeS005G007082P04U = N3.frac (1598651341538766691) (3904186467964045000) := by simp only [q11EdgeS005G007082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1598651341538766691 : Int) * (1598651341538766691 : Int) * (15242671976633564975087412762025000000 : Int) = (2555686111803698467396834809331089481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P04U * q11EdgeS005G007082P04U) = N3.frac (2555686111803698467396834809331089481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04U ^ 2) = (q11EdgeS005G007082P04U * q11EdgeS005G007082P04U) := pow_two q11EdgeS005G007082P04U
  have hBridge8 : (q11EdgeS005G007082P04U ^ 2) = N3.frac (2555686111803698467396834809331089481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2555686111803698467396834809331089481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (22527174625104195236396834809331089481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082P04U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (22527174625104195236396834809331089481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082P04LogArgument = N3.frac (22527174625104195236396834809331089481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22527174625104195236396834809331089481 : Int) * 15242671976633564975087412762025000000 = (22527174625104195236396834809331089481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082P04U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082P04AtanArgument_exact : q11EdgeS005G007082P04U / q11EdgeS005G007082Y = q11EdgeS005G007082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G007082P04U = N3.frac (1598651341538766691) (3904186467964045000) := by simp only [q11EdgeS005G007082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1598651341538766691 : Int) * 780837293592809 * (4468947137000000000 : Int) = (1598651341538766691 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P04U / q11EdgeS005G007082Y) = N3.frac (1598651341538766691) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082P04AtanArgument = N3.frac (1598651341538766691) (4468947137000000000) := by simp only [q11EdgeS005G007082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1598651341538766691 : Int) * 4468947137000000000 = (1598651341538766691 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P04U / q11EdgeS005G007082Y) = q11EdgeS005G007082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082P04LogK : Int := 1
def q11EdgeS005G007082P04LogDown : Rat := ((406242594461 : Rat) / 549755813888)
def q11EdgeS005G007082P04LogUp : Rat := ((812485188923 : Rat) / 1099511627776)
def q11EdgeS005G007082P04LogY : Rat := ((-143513219427 : Rat) / 955998408349)
theorem q11EdgeS005G007082P04LogK_exact : logRed q11EdgeS005G007082P04LogArgument = q11EdgeS005G007082P04LogK := by
  have hBridge1 : q11EdgeS005G007082P04LogArgument = N3.frac (22527174625104195236396834809331089481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1489877489049415584275099447076548921 : Int) * 22527174625104195236396834809331089481 + (-2201892845117859542972634702627270261 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082P04LogArgument.num = (22527174625104195236396834809331089481 : Int) ∧ q11EdgeS005G007082P04LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (1489877489049415584275099447076548921) (-2201892845117859542972634702627270261) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 22527174625104195236396834809331089481 := by decide +kernel
  have hInt6 : (22527174625104195236396834809331089481 : Nat) < 2 ^ (124 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 22527174625104195236396834809331089481 = 124 := N3.log2 hInt5 hInt6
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
  have hInt21 : (22527174625104195236396834809331089481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (22527174625104195236396834809331089481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P04LogArgument / pow2z (1 : Int)) = N3.frac (22527174625104195236396834809331089481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (22527174625104195236396834809331089481 : Int) * 3 ≤ (4 : Int) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (30485343953267129950174825524050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 30485343953267129950174825524050000000 ≤ (22527174625104195236396834809331089481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 123 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22527174625104195236396834809331089481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G007082P04LogDown_exact : rdn (q11EdgeS005G007082P04LogArgument / pow2z q11EdgeS005G007082P04LogK) = q11EdgeS005G007082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P04LogArgument = N3.frac (22527174625104195236396834809331089481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22527174625104195236396834809331089481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (22527174625104195236396834809331089481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P04LogArgument / pow2z q11EdgeS005G007082P04LogK) = N3.frac (22527174625104195236396834809331089481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : (812485188922 : Int) * 30485343953267129950174825524050000000 ≤ (22527174625104195236396834809331089481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (22527174625104195236396834809331089481 : Int) * 1099511627776 < ((812485188922 : Int)+1) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082P04LogArgument / pow2z q11EdgeS005G007082P04LogK)) = N3.frac (812485188922) 1099511627776 := root129_rdn_cert (812485188922 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P04LogDown = N3.frac (406242594461) (549755813888) := by simp only [q11EdgeS005G007082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (812485188922 : Int) * 549755813888 = (406242594461 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082P04LogArgument / pow2z q11EdgeS005G007082P04LogK)) = q11EdgeS005G007082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P04LogUp_exact : rup (q11EdgeS005G007082P04LogArgument / pow2z q11EdgeS005G007082P04LogK) = q11EdgeS005G007082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P04LogArgument = N3.frac (22527174625104195236396834809331089481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22527174625104195236396834809331089481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (22527174625104195236396834809331089481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P04LogArgument / pow2z q11EdgeS005G007082P04LogK) = N3.frac (22527174625104195236396834809331089481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : ((812485188923 : Int)-1) * 30485343953267129950174825524050000000 < (22527174625104195236396834809331089481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (22527174625104195236396834809331089481 : Int) * 1099511627776 ≤ (812485188923 : Int) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082P04LogArgument / pow2z q11EdgeS005G007082P04LogK)) = N3.frac (812485188923) 1099511627776 := root129_rup_cert (812485188923 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P04LogUp = N3.frac (812485188923) (1099511627776) := by simp only [q11EdgeS005G007082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (812485188923 : Int) * 1099511627776 = (812485188923 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082P04LogArgument / pow2z q11EdgeS005G007082P04LogK)) = q11EdgeS005G007082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P04LogY_exact : logCoordinate q11EdgeS005G007082P04LogDown = q11EdgeS005G007082P04LogY := by
  have hBridge1 : q11EdgeS005G007082P04LogDown = N3.frac (406242594461) (549755813888) := by simp only [q11EdgeS005G007082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((406242594461 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-143513219427 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082P04LogDown - (1 : Rat)) = N3.frac (-143513219427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((406242594461 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (955998408349 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P04LogDown + (1 : Rat)) = N3.frac (955998408349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-143513219427 : Int) * 549755813888 * (955998408349 : Int) = (-143513219427 : Int) * 549755813888 * (955998408349 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082P04LogDown - (1 : Rat)) / (q11EdgeS005G007082P04LogDown + (1 : Rat))) = N3.frac (-143513219427) (955998408349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082P04LogDown = ((q11EdgeS005G007082P04LogDown - (1 : Rat)) / (q11EdgeS005G007082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082P04LogDown = N3.frac (-143513219427) (955998408349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-143513219427 : Int) * 955998408349 = (-143513219427 : Int) * 955998408349 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082P04LogDown = q11EdgeS005G007082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082P04LogH0 : Rat := ((247358644379346484895855202629645513936510039850131046535299825318973331063743550498749576732142448505231854473602884667372 : Rat) / 245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385)
def q11EdgeS005G007082P04LogH1 : Rat := ((272298915824414353785784426926864731705659468914917328332490556608341061229575358970952713706739009 : Rat) / 805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155)
def q11EdgeS005G007082P04LogH2 : Rat := ((59743636159732421899276239703923385546151662192011768654501249096659737952 : Rat) / 293902814349547292238680428646213814244045029071376619215043385703780399385)
def q11EdgeS005G007082P04LogH3 : Rat := ((9352021997960518049814426987546118855632560936935 : Rat) / 64316055608629184532843296743192721626471217773277)
def q11EdgeS005G007082P04LogH4 : Rat := ((10238626921776755133838772 : Rat) / 90479362719816313937674299)
def q11EdgeS005G007082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P04LogP1 : Rat := ((20596044150302250208329 : Rat) / 913932956765821352905801)
def q11EdgeS005G007082P04LogP2 : Rat := ((424197034641199539770272918639134923900972241 : Rat) / 835273449462716682244718139521983397746379451601)
def q11EdgeS005G007082P04LogP3 : Rat := ((8736780853897438772161068480503004720931179901481848571207895995289 : Rat) / 763383933375447512308260853626529387646870205380199010948164638191637401)
def q11EdgeS005G007082P04LogP4 : Rat := ((179943124198387042356566476716098504353732279014124723228306911174040053565095865052562081 : Rat) / 697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201)
def q11EdgeS005G007082P04LogP5 : Rat := ((3706116530533300729940096801532758176107015536584032168057450824620002506427383439771651235266869509517455772649 : Rat) / 637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001)
def q11EdgeS005G007082P04LogP6 : Rat := ((76331339689028859372518701414738877092327269841466990234462440364137680646471116694343973566139827660358105790314475508895203910193521 : Rat) / 582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801)
theorem q11EdgeS005G007082P04LogH6_exact : hsum (q11EdgeS005G007082P04LogY ^ 2) 6 0 = q11EdgeS005G007082P04LogH6 := by
  have hBridge1 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge8 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082P04LogH5_exact : hsum (q11EdgeS005G007082P04LogY ^ 2) 5 1 = q11EdgeS005G007082P04LogH5 := by
  have hBridge1 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge8 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20596044150302250208329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 913932956765821352905801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH6)) = q11EdgeS005G007082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 5 0 q11EdgeS005G007082P04LogH6 q11EdgeS005G007082P04LogH5 q11EdgeS005G007082P04LogH6_exact hBridge32
theorem q11EdgeS005G007082P04LogH4_exact : hsum (q11EdgeS005G007082P04LogY ^ 2) 4 2 = q11EdgeS005G007082P04LogH4 := by
  have hBridge1 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge8 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P04LogH4 = N3.frac (10238626921776755133838772) (90479362719816313937674299) := by simp only [q11EdgeS005G007082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10053262524424034881963811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20596044150302250208329 : Int) * (1 : Int) * (10053262524424034881963811 : Int) = (20596044150302250208329 : Int) * 913932956765821352905801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH5) = N3.frac (20596044150302250208329) (10053262524424034881963811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10053262524424034881963811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (90479362719816313937674299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10053262524424034881963811 + (20596044150302250208329 : Int) * 9) * (90479362719816313937674299 : Int) = (10238626921776755133838772 : Int) * 9 * 10053262524424034881963811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH5)) = N3.frac (10238626921776755133838772) (90479362719816313937674299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90479362719816313937674299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90479362719816313937674299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10238626921776755133838772 : Int) * 90479362719816313937674299 = (10238626921776755133838772 : Int) * 90479362719816313937674299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH5)) = q11EdgeS005G007082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 4 1 q11EdgeS005G007082P04LogH5 q11EdgeS005G007082P04LogH4 q11EdgeS005G007082P04LogH5_exact hBridge32
theorem q11EdgeS005G007082P04LogH3_exact : hsum (q11EdgeS005G007082P04LogY ^ 2) 3 3 = q11EdgeS005G007082P04LogH3 := by
  have hBridge1 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge8 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P04LogH3 = N3.frac (9352021997960518049814426987546118855632560936935) (64316055608629184532843296743192721626471217773277) := by simp only [q11EdgeS005G007082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P04LogH4 = N3.frac (10238626921776755133838772) (90479362719816313937674299) := by simp only [q11EdgeS005G007082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (90479362719816313937674299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9188007944089883504691899534741817375210173967611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20596044150302250208329 : Int) * (10238626921776755133838772 : Int) * (9188007944089883504691899534741817375210173967611 : Int) = (23430579124376363588932493257757354346055281332 : Int) * 913932956765821352905801 * 90479362719816313937674299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH4) = N3.frac (23430579124376363588932493257757354346055281332) (9188007944089883504691899534741817375210173967611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9188007944089883504691899534741817375210173967611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (64316055608629184532843296743192721626471217773277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9188007944089883504691899534741817375210173967611 + (23430579124376363588932493257757354346055281332 : Int) * 7) * (64316055608629184532843296743192721626471217773277 : Int) = (9352021997960518049814426987546118855632560936935 : Int) * 7 * 9188007944089883504691899534741817375210173967611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH4)) = N3.frac (9352021997960518049814426987546118855632560936935) (64316055608629184532843296743192721626471217773277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64316055608629184532843296743192721626471217773277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (64316055608629184532843296743192721626471217773277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9352021997960518049814426987546118855632560936935 : Int) * 64316055608629184532843296743192721626471217773277 = (9352021997960518049814426987546118855632560936935 : Int) * 64316055608629184532843296743192721626471217773277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH4)) = q11EdgeS005G007082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 3 2 q11EdgeS005G007082P04LogH4 q11EdgeS005G007082P04LogH3 q11EdgeS005G007082P04LogH4_exact hBridge32
theorem q11EdgeS005G007082P04LogH2_exact : hsum (q11EdgeS005G007082P04LogY ^ 2) 2 4 = q11EdgeS005G007082P04LogH2 := by
  have hBridge1 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge8 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P04LogH2 = N3.frac (59743636159732421899276239703923385546151662192011768654501249096659737952) (293902814349547292238680428646213814244045029071376619215043385703780399385) := by simp only [q11EdgeS005G007082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P04LogH3 = N3.frac (9352021997960518049814426987546118855632560936935) (64316055608629184532843296743192721626471217773277) := by simp only [q11EdgeS005G007082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (64316055608629184532843296743192721626471217773277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58780562869909458447736085729242762848809005814275323843008677140756079877 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20596044150302250208329 : Int) * (9352021997960518049814426987546118855632560936935 : Int) * (58780562869909458447736085729242762848809005814275323843008677140756079877 : Int) = (192614657964592690308030794936124539468531275547288962298514391180731615 : Int) * 913932956765821352905801 * 64316055608629184532843296743192721626471217773277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH3) = N3.frac (192614657964592690308030794936124539468531275547288962298514391180731615) (58780562869909458447736085729242762848809005814275323843008677140756079877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58780562869909458447736085729242762848809005814275323843008677140756079877 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (293902814349547292238680428646213814244045029071376619215043385703780399385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58780562869909458447736085729242762848809005814275323843008677140756079877 + (192614657964592690308030794936124539468531275547288962298514391180731615 : Int) * 5) * (293902814349547292238680428646213814244045029071376619215043385703780399385 : Int) = (59743636159732421899276239703923385546151662192011768654501249096659737952 : Int) * 5 * 58780562869909458447736085729242762848809005814275323843008677140756079877 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH3)) = N3.frac (59743636159732421899276239703923385546151662192011768654501249096659737952) (293902814349547292238680428646213814244045029071376619215043385703780399385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (293902814349547292238680428646213814244045029071376619215043385703780399385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (293902814349547292238680428646213814244045029071376619215043385703780399385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59743636159732421899276239703923385546151662192011768654501249096659737952 : Int) * 293902814349547292238680428646213814244045029071376619215043385703780399385 = (59743636159732421899276239703923385546151662192011768654501249096659737952 : Int) * 293902814349547292238680428646213814244045029071376619215043385703780399385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH3)) = q11EdgeS005G007082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 2 3 q11EdgeS005G007082P04LogH3 q11EdgeS005G007082P04LogH2 q11EdgeS005G007082P04LogH3_exact hBridge32
theorem q11EdgeS005G007082P04LogH1_exact : hsum (q11EdgeS005G007082P04LogY ^ 2) 1 5 = q11EdgeS005G007082P04LogH1 := by
  have hBridge1 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge8 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P04LogH1 = N3.frac (272298915824414353785784426926864731705659468914917328332490556608341061229575358970952713706739009) (805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155) := by simp only [q11EdgeS005G007082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P04LogH2 = N3.frac (59743636159732421899276239703923385546151662192011768654501249096659737952) (293902814349547292238680428646213814244045029071376619215043385703780399385) := by simp only [q11EdgeS005G007082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (293902814349547292238680428646213814244045029071376619215043385703780399385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (268607468120278024965485832762780908878966942669929709856882179570839878224725722841990658063332385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20596044150302250208329 : Int) * (59743636159732421899276239703923385546151662192011768654501249096659737952 : Int) * (268607468120278024965485832762780908878966942669929709856882179570839878224725722841990658063332385 : Int) = (1230482568045442940099531388027940942230842081662539491869459012500394334949878709654018547802208 : Int) * 913932956765821352905801 * 293902814349547292238680428646213814244045029071376619215043385703780399385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH2) = N3.frac (1230482568045442940099531388027940942230842081662539491869459012500394334949878709654018547802208) (268607468120278024965485832762780908878966942669929709856882179570839878224725722841990658063332385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (268607468120278024965485832762780908878966942669929709856882179570839878224725722841990658063332385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 268607468120278024965485832762780908878966942669929709856882179570839878224725722841990658063332385 + (1230482568045442940099531388027940942230842081662539491869459012500394334949878709654018547802208 : Int) * 3) * (805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155 : Int) = (272298915824414353785784426926864731705659468914917328332490556608341061229575358970952713706739009 : Int) * 3 * 268607468120278024965485832762780908878966942669929709856882179570839878224725722841990658063332385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH2)) = N3.frac (272298915824414353785784426926864731705659468914917328332490556608341061229575358970952713706739009) (805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (272298915824414353785784426926864731705659468914917328332490556608341061229575358970952713706739009 : Int) * 805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155 = (272298915824414353785784426926864731705659468914917328332490556608341061229575358970952713706739009 : Int) * 805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH2)) = q11EdgeS005G007082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 1 4 q11EdgeS005G007082P04LogH2 q11EdgeS005G007082P04LogH1 q11EdgeS005G007082P04LogH2_exact hBridge32
theorem q11EdgeS005G007082P04LogH0_exact : hsum (q11EdgeS005G007082P04LogY ^ 2) 0 6 = q11EdgeS005G007082P04LogH0 := by
  have hBridge1 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge8 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P04LogH0 = N3.frac (247358644379346484895855202629645513936510039850131046535299825318973331063743550498749576732142448505231854473602884667372) (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385) := by simp only [q11EdgeS005G007082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P04LogH1 = N3.frac (272298915824414353785784426926864731705659468914917328332490556608341061229575358970952713706739009) (805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155) := by simp only [q11EdgeS005G007082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20596044150302250208329 : Int) * (272298915824414353785784426926864731705659468914917328332490556608341061229575358970952713706739009 : Int) * (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 : Int) = (1869426830799691360833808590861442029388331989680676051307962215142591373418827877511188252070494066222905703093827001987 : Int) * 913932956765821352905801 * 805822404360834074896457498288342726636900828009789129570646538712519634674177168525971974189997155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH1) = N3.frac (1869426830799691360833808590861442029388331989680676051307962215142591373418827877511188252070494066222905703093827001987) (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 + (1869426830799691360833808590861442029388331989680676051307962215142591373418827877511188252070494066222905703093827001987 : Int) * 1) * (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 : Int) = (247358644379346484895855202629645513936510039850131046535299825318973331063743550498749576732142448505231854473602884667372 : Int) * 1 * 245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH1)) = N3.frac (247358644379346484895855202629645513936510039850131046535299825318973331063743550498749576732142448505231854473602884667372) (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (247358644379346484895855202629645513936510039850131046535299825318973331063743550498749576732142448505231854473602884667372 : Int) * 245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 = (247358644379346484895855202629645513936510039850131046535299825318973331063743550498749576732142448505231854473602884667372 : Int) * 245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P04LogY ^ 2) * q11EdgeS005G007082P04LogH1)) = q11EdgeS005G007082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 0 5 q11EdgeS005G007082P04LogH1 q11EdgeS005G007082P04LogH0 q11EdgeS005G007082P04LogH1_exact hBridge32
theorem q11EdgeS005G007082P04LogP0_exact : (q11EdgeS005G007082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P04LogP0 := by
  have hBridge1 : q11EdgeS005G007082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082P04LogP1_exact : (q11EdgeS005G007082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P04LogP1 := by
  have hBridge1 : q11EdgeS005G007082P04LogP1 = N3.frac (20596044150302250208329) (913932956765821352905801) := by simp only [q11EdgeS005G007082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge10 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (20596044150302250208329 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 1 * 913932956765821352905801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P04LogP0 * (q11EdgeS005G007082P04LogY ^ 2)) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20596044150302250208329 : Int) * 913932956765821352905801 = (20596044150302250208329 : Int) * 913932956765821352905801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P04LogP0 * (q11EdgeS005G007082P04LogY ^ 2)) = q11EdgeS005G007082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 0 q11EdgeS005G007082P04LogP0 q11EdgeS005G007082P04LogP1 q11EdgeS005G007082P04LogP0_exact hBridge19
theorem q11EdgeS005G007082P04LogP2_exact : (q11EdgeS005G007082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P04LogP2 := by
  have hBridge1 : q11EdgeS005G007082P04LogP2 = N3.frac (424197034641199539770272918639134923900972241) (835273449462716682244718139521983397746379451601) := by simp only [q11EdgeS005G007082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P04LogP1 = N3.frac (20596044150302250208329) (913932956765821352905801) := by simp only [q11EdgeS005G007082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge10 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge9.trans hBridge8
  have hInt11 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (835273449462716682244718139521983397746379451601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20596044150302250208329 : Int) * (20596044150302250208329 : Int) * (835273449462716682244718139521983397746379451601 : Int) = (424197034641199539770272918639134923900972241 : Int) * 913932956765821352905801 * 913932956765821352905801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P04LogP1 * (q11EdgeS005G007082P04LogY ^ 2)) = N3.frac (424197034641199539770272918639134923900972241) (835273449462716682244718139521983397746379451601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (835273449462716682244718139521983397746379451601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (835273449462716682244718139521983397746379451601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (424197034641199539770272918639134923900972241 : Int) * 835273449462716682244718139521983397746379451601 = (424197034641199539770272918639134923900972241 : Int) * 835273449462716682244718139521983397746379451601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P04LogP1 * (q11EdgeS005G007082P04LogY ^ 2)) = q11EdgeS005G007082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 1 q11EdgeS005G007082P04LogP1 q11EdgeS005G007082P04LogP2 q11EdgeS005G007082P04LogP1_exact hBridge19
theorem q11EdgeS005G007082P04LogP3_exact : (q11EdgeS005G007082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P04LogP3 := by
  have hBridge1 : q11EdgeS005G007082P04LogP3 = N3.frac (8736780853897438772161068480503004720931179901481848571207895995289) (763383933375447512308260853626529387646870205380199010948164638191637401) := by simp only [q11EdgeS005G007082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P04LogP2 = N3.frac (424197034641199539770272918639134923900972241) (835273449462716682244718139521983397746379451601) := by simp only [q11EdgeS005G007082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge10 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge9.trans hBridge8
  have hInt11 : (835273449462716682244718139521983397746379451601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (763383933375447512308260853626529387646870205380199010948164638191637401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (424197034641199539770272918639134923900972241 : Int) * (20596044150302250208329 : Int) * (763383933375447512308260853626529387646870205380199010948164638191637401 : Int) = (8736780853897438772161068480503004720931179901481848571207895995289 : Int) * 835273449462716682244718139521983397746379451601 * 913932956765821352905801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P04LogP2 * (q11EdgeS005G007082P04LogY ^ 2)) = N3.frac (8736780853897438772161068480503004720931179901481848571207895995289) (763383933375447512308260853626529387646870205380199010948164638191637401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (763383933375447512308260853626529387646870205380199010948164638191637401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (763383933375447512308260853626529387646870205380199010948164638191637401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8736780853897438772161068480503004720931179901481848571207895995289 : Int) * 763383933375447512308260853626529387646870205380199010948164638191637401 = (8736780853897438772161068480503004720931179901481848571207895995289 : Int) * 763383933375447512308260853626529387646870205380199010948164638191637401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P04LogP2 * (q11EdgeS005G007082P04LogY ^ 2)) = q11EdgeS005G007082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 2 q11EdgeS005G007082P04LogP2 q11EdgeS005G007082P04LogP3 q11EdgeS005G007082P04LogP2_exact hBridge19
theorem q11EdgeS005G007082P04LogP4_exact : (q11EdgeS005G007082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P04LogP4 := by
  have hBridge1 : q11EdgeS005G007082P04LogP4 = N3.frac (179943124198387042356566476716098504353732279014124723228306911174040053565095865052562081) (697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201) := by simp only [q11EdgeS005G007082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P04LogP3 = N3.frac (8736780853897438772161068480503004720931179901481848571207895995289) (763383933375447512308260853626529387646870205380199010948164638191637401) := by simp only [q11EdgeS005G007082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge10 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge9.trans hBridge8
  have hInt11 : (763383933375447512308260853626529387646870205380199010948164638191637401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8736780853897438772161068480503004720931179901481848571207895995289 : Int) * (20596044150302250208329 : Int) * (697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201 : Int) = (179943124198387042356566476716098504353732279014124723228306911174040053565095865052562081 : Int) * 763383933375447512308260853626529387646870205380199010948164638191637401 * 913932956765821352905801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P04LogP3 * (q11EdgeS005G007082P04LogY ^ 2)) = N3.frac (179943124198387042356566476716098504353732279014124723228306911174040053565095865052562081) (697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (179943124198387042356566476716098504353732279014124723228306911174040053565095865052562081 : Int) * 697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201 = (179943124198387042356566476716098504353732279014124723228306911174040053565095865052562081 : Int) * 697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P04LogP3 * (q11EdgeS005G007082P04LogY ^ 2)) = q11EdgeS005G007082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 3 q11EdgeS005G007082P04LogP3 q11EdgeS005G007082P04LogP4 q11EdgeS005G007082P04LogP3_exact hBridge19
theorem q11EdgeS005G007082P04LogP5_exact : (q11EdgeS005G007082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P04LogP5 := by
  have hBridge1 : q11EdgeS005G007082P04LogP5 = N3.frac (3706116530533300729940096801532758176107015536584032168057450824620002506427383439771651235266869509517455772649) (637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001) := by simp only [q11EdgeS005G007082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P04LogP4 = N3.frac (179943124198387042356566476716098504353732279014124723228306911174040053565095865052562081) (697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201) := by simp only [q11EdgeS005G007082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge10 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge9.trans hBridge8
  have hInt11 : (697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (179943124198387042356566476716098504353732279014124723228306911174040053565095865052562081 : Int) * (20596044150302250208329 : Int) * (637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001 : Int) = (3706116530533300729940096801532758176107015536584032168057450824620002506427383439771651235266869509517455772649 : Int) * 697681735377345519390872292890340023062251799142674571056836830054129553830456422966209501463201 * 913932956765821352905801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P04LogP4 * (q11EdgeS005G007082P04LogY ^ 2)) = N3.frac (3706116530533300729940096801532758176107015536584032168057450824620002506427383439771651235266869509517455772649) (637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3706116530533300729940096801532758176107015536584032168057450824620002506427383439771651235266869509517455772649 : Int) * 637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001 = (3706116530533300729940096801532758176107015536584032168057450824620002506427383439771651235266869509517455772649 : Int) * 637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P04LogP4 * (q11EdgeS005G007082P04LogY ^ 2)) = q11EdgeS005G007082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 4 q11EdgeS005G007082P04LogP4 q11EdgeS005G007082P04LogP5 q11EdgeS005G007082P04LogP4_exact hBridge19
theorem q11EdgeS005G007082P04LogP6_exact : (q11EdgeS005G007082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P04LogP6 := by
  have hBridge1 : q11EdgeS005G007082P04LogP6 = N3.frac (76331339689028859372518701414738877092327269841466990234462440364137680646471116694343973566139827660358105790314475508895203910193521) (582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801) := by simp only [q11EdgeS005G007082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P04LogP5 = N3.frac (3706116530533300729940096801532758176107015536584032168057450824620002506427383439771651235266869509517455772649) (637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001) := by simp only [q11EdgeS005G007082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge10 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge9.trans hBridge8
  have hInt11 : (637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3706116530533300729940096801532758176107015536584032168057450824620002506427383439771651235266869509517455772649 : Int) * (20596044150302250208329 : Int) * (582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801 : Int) = (76331339689028859372518701414738877092327269841466990234462440364137680646471116694343973566139827660358105790314475508895203910193521 : Int) * 637634331294926736454601023477361225732783656780390572685693150919040882312531747068151658389797284257166100702620929001 * 913932956765821352905801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P04LogP5 * (q11EdgeS005G007082P04LogY ^ 2)) = N3.frac (76331339689028859372518701414738877092327269841466990234462440364137680646471116694343973566139827660358105790314475508895203910193521) (582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76331339689028859372518701414738877092327269841466990234462440364137680646471116694343973566139827660358105790314475508895203910193521 : Int) * 582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801 = (76331339689028859372518701414738877092327269841466990234462440364137680646471116694343973566139827660358105790314475508895203910193521 : Int) * 582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P04LogP5 * (q11EdgeS005G007082P04LogY ^ 2)) = q11EdgeS005G007082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04LogY ^ 2) 5 q11EdgeS005G007082P04LogP5 q11EdgeS005G007082P04LogP6 q11EdgeS005G007082P04LogP5_exact hBridge19
def q11EdgeS005G007082P04LogPositive : QI := ⟨((429495058441 : Rat) / 1099511627776), ((107373764633 : Rat) / 274877906944)⟩
theorem q11EdgeS005G007082P04LogPositive_exact : logPos q11EdgeS005G007082P04LogArgument q11EdgeS005G007082P04LogK = q11EdgeS005G007082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082P04LogArgument q11EdgeS005G007082P04LogK q11EdgeS005G007082P04LogDown q11EdgeS005G007082P04LogUp q11EdgeS005G007082P04LogY q11EdgeS005G007082P04LogH0 q11EdgeS005G007082P04LogP6 q11EdgeS005G007082P04LogPositive
    q11EdgeS005G007082P04LogDown_exact q11EdgeS005G007082P04LogUp_exact q11EdgeS005G007082P04LogY_exact q11EdgeS005G007082P04LogH0_exact q11EdgeS005G007082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P04LogDown = N3.frac (406242594461) (549755813888) := by simp only [q11EdgeS005G007082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P04LogUp = N3.frac (812485188923) (1099511627776) := by simp only [q11EdgeS005G007082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P04LogY = N3.frac (-143513219427) (955998408349) := by simp only [q11EdgeS005G007082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082P04LogH0 = N3.frac (247358644379346484895855202629645513936510039850131046535299825318973331063743550498749576732142448505231854473602884667372) (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385) := by simp only [q11EdgeS005G007082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P04LogP6 = N3.frac (76331339689028859372518701414738877092327269841466990234462440364137680646471116694343973566139827660358105790314475508895203910193521) (582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801) := by simp only [q11EdgeS005G007082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (406242594461 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (955998408349 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-143513219427 : Int) * 1 < (0 : Int) * 955998408349 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G007082P04LogY) = N3.frac (143513219427) (955998408349) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-143513219427) (955998408349))
  have hInt18 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-143513219427 : Int) * (247358644379346484895855202629645513936510039850131046535299825318973331063743550498749576732142448505231854473602884667372 : Int) * (234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365 : Int) = (-35499235407978412313720008937807864056796551895600371076125631932236589927312143486783103294683332816152387288580302366528731743435844 : Int) * 955998408349 * 245489217548546793535021394038784071907121707860450370483991863103830739690324722621238388480071954439008948770509057665385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogH0) = N3.frac (-35499235407978412313720008937807864056796551895600371076125631932236589927312143486783103294683332816152387288580302366528731743435844) (234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-35499235407978412313720008937807864056796551895600371076125631932236589927312143486783103294683332816152387288580302366528731743435844 : Int) * (234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365 : Int) = (-70998470815956824627440017875615728113593103791200742152251263864473179854624286973566206589366665632304774577160604733057463486871688 : Int) * 1 * 234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogH0)) = N3.frac (-70998470815956824627440017875615728113593103791200742152251263864473179854624286973566206589366665632304774577160604733057463486871688) (234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (557112880884769986137970486883816734961619575293434804319295218733120387833145815947823869752821803554019061074329461065472960521591149117228908938846953549 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (143513219427 : Int) * (76331339689028859372518701414738877092327269841466990234462440364137680646471116694343973566139827660358105790314475508895203910193521 : Int) * (557112880884769986137970486883816734961619575293434804319295218733120387833145815947823869752821803554019061074329461065472960521591149117228908938846953549 : Int) = (10954556301948472639663801929794515800058747214854291673095674381368392744255860583373109568212512784384936865683480575042494889111511181306732467 : Int) * 955998408349 * 582755029735769686302852992161176319341076810499666645318212244885939511279973728273314277930717140437119618155028051395424677929576569462034801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) = N3.frac (10954556301948472639663801929794515800058747214854291673095674381368392744255860583373109568212512784384936865683480575042494889111511181306732467) (557112880884769986137970486883816734961619575293434804319295218733120387833145815947823869752821803554019061074329461065472960521591149117228908938846953549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (955998408349 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-143513219427 : Int) * (-143513219427 : Int) * (913932956765821352905801 : Int) = (20596044150302250208329 : Int) * 955998408349 * 955998408349 := by decide +kernel
  have hBridge37 : (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) = N3.frac (20596044150302250208329) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G007082P04LogY ^ 2) = (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogY) := pow_two q11EdgeS005G007082P04LogY
  have hBridge39 : (q11EdgeS005G007082P04LogY ^ 2) = N3.frac (20596044150302250208329) (913932956765821352905801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 913932956765821352905801 - (20596044150302250208329 : Int) * 1) * (913932956765821352905801 : Int) = (893336912615519102697472 : Int) * 1 * 913932956765821352905801 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2)) = N3.frac (893336912615519102697472) (913932956765821352905801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (557112880884769986137970486883816734961619575293434804319295218733120387833145815947823869752821803554019061074329461065472960521591149117228908938846953549 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (913932956765821352905801 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (544557997721338024755007739363880077494619693021584932397373147925526426463059430424968061720528511345638985574922412370421549997466873200455749979999305728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (893336912615519102697472 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (10954556301948472639663801929794515800058747214854291673095674381368392744255860583373109568212512784384936865683480575042494889111511181306732467 : Int) * 913932956765821352905801 * (544557997721338024755007739363880077494619693021584932397373147925526426463059430424968061720528511345638985574922412370421549997466873200455749979999305728 : Int) = (10954556301948472639663801929794515800058747214854291673095674381368392744255860583373109568212512784384936865683480575042494889111511181306732467 : Int) * 557112880884769986137970486883816734961619575293434804319295218733120387833145815947823869752821803554019061074329461065472960521591149117228908938846953549 * (893336912615519102697472 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) / ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2))) = N3.frac (10954556301948472639663801929794515800058747214854291673095674381368392744255860583373109568212512784384936865683480575042494889111511181306732467) (544557997721338024755007739363880077494619693021584932397373147925526426463059430424968061720528511345638985574922412370421549997466873200455749979999305728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (544557997721338024755007739363880077494619693021584932397373147925526426463059430424968061720528511345638985574922412370421549997466873200455749979999305728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (272278998860669012377503869681940038747309846510792466198686573962763213231529715212484030860264255672819492787461206185210774998733436600227874989999652864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (10954556301948472639663801929794515800058747214854291673095674381368392744255860583373109568212512784384936865683480575042494889111511181306732467 : Int) * (272278998860669012377503869681940038747309846510792466198686573962763213231529715212484030860264255672819492787461206185210774998733436600227874989999652864 : Int) = (10954556301948472639663801929794515800058747214854291673095674381368392744255860583373109568212512784384936865683480575042494889111511181306732467 : Int) * 1 * 544557997721338024755007739363880077494619693021584932397373147925526426463059430424968061720528511345638985574922412370421549997466873200455749979999305728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) / ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2)))) = N3.frac (10954556301948472639663801929794515800058747214854291673095674381368392744255860583373109568212512784384936865683480575042494889111511181306732467) (272278998860669012377503869681940038747309846510792466198686573962763213231529715212484030860264255672819492787461206185210774998733436600227874989999652864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G007082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G007082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G007082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((812485188923 : Int) * 549755813888 - (406242594461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G007082P04LogUp - q11EdgeS005G007082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (812485188922 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (406242594461 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (812485188922 : Int) = (1 : Int) * 1099511627776 * (406242594461 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P04LogUp - q11EdgeS005G007082P04LogDown) / q11EdgeS005G007082P04LogDown) = N3.frac (1) (812485188922) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (272278998860669012377503869681940038747309846510792466198686573962763213231529715212484030860264255672819492787461206185210774998733436600227874989999652864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-70998470815956824627440017875615728113593103791200742152251263864473179854624286973566206589366665632304774577160604733057463486871688 : Int) * 272278998860669012377503869681940038747309846510792466198686573962763213231529715212484030860264255672819492787461206185210774998733436600227874989999652864 - (10954556301948472639663801929794515800058747214854291673095674381368392744255860583373109568212512784384936865683480575042494889111511181306732467 : Int) * 234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365) * (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 : Int) = (-2882979760344768792728797153144040222081064115666746976347039458900587977929313942524051938010020153667451437664654808945437257347603104862519316804805907833 : Int) * 234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365 * 272278998860669012377503869681940038747309846510792466198686573962763213231529715212484030860264255672819492787461206185210774998733436600227874989999652864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) / ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2))))) = N3.frac (-2882979760344768792728797153144040222081064115666746976347039458900587977929313942524051938010020153667451437664654808945437257347603104862519316804805907833) (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G007082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-2882979760344768792728797153144040222081064115666746976347039458900587977929313942524051938010020153667451437664654808945437257347603104862519316804805907833 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240) * (908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000 : Int) = (355010028187154412845479008000601791823143181011865012584992310786919641697136639919272825151902106912594255600641879099513124327287028502364369663020506609396898491661783 : Int) * 9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) / ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2))))) + ((q11EdgeS005G007082P04LogK : Rat) * L2.lo)) = N3.frac (355010028187154412845479008000601791823143181011865012584992310786919641697136639919272825151902106912594255600641879099513124327287028502364369663020506609396898491661783) (908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (272278998860669012377503869681940038747309846510792466198686573962763213231529715212484030860264255672819492787461206185210774998733436600227874989999652864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-70998470815956824627440017875615728113593103791200742152251263864473179854624286973566206589366665632304774577160604733057463486871688 : Int) * 272278998860669012377503869681940038747309846510792466198686573962763213231529715212484030860264255672819492787461206185210774998733436600227874989999652864 + (10954556301948472639663801929794515800058747214854291673095674381368392744255860583373109568212512784384936865683480575042494889111511181306732467 : Int) * 234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365) * (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 : Int) = (-2882979759577949851592404068367574086995448009662634671307239041783890771233526450426141697173902483892575542757709228347593617094628462624713534113334635143 : Int) * 234687301243252134257427975890740729518501517672417116389003589911129286068649775980868814570246525748686200221574339598595917832299365 * 272278998860669012377503869681940038747309846510792466198686573962763213231529715212484030860264255672819492787461206185210774998733436600227874989999652864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) / ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2))))) = N3.frac (-2882979759577949851592404068367574086995448009662634671307239041783890771233526450426141697173902483892575542757709228347593617094628462624713534113334635143) (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (812485188922 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2882979759577949851592404068367574086995448009662634671307239041783890771233526450426141697173902483892575542757709228347593617094628462624713534113334635143 : Int) * 812485188922 + (1 : Int) * 9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240) * (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 : Int) = (-2882979759566220696292025676427875417595870317706304246925224233857649071943985844403245066497939628558809758056638925570364005548926443894719887740603673223 : Int) * 9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 * 812485188922 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) / ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2))))) + ((q11EdgeS005G007082P04LogUp - q11EdgeS005G007082P04LogDown) / q11EdgeS005G007082P04LogDown)) = N3.frac (-2882979759566220696292025676427875417595870317706304246925224233857649071943985844403245066497939628558809758056638925570364005548926443894719887740603673223) (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G007082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2882979759566220696292025676427875417595870317706304246925224233857649071943985844403245066497939628558809758056638925570364005548926443894719887740603673223 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240) * (908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000 : Int) = (355010028261402545212260361157291265921196773064258986009710315935885157053418123398725300125121412441337867955695316554082171687348464505504037764250928142123946948297257 : Int) * 9529764960123415433212635438867901356155844627877736316954030088696712463103540032436941080109248948548682247561142216482377124955670281007975624649987850240 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) / ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2))))) + ((q11EdgeS005G007082P04LogUp - q11EdgeS005G007082P04LogDown) / q11EdgeS005G007082P04LogDown)) + ((q11EdgeS005G007082P04LogK : Rat) * L2.hi)) = N3.frac (355010028261402545212260361157291265921196773064258986009710315935885157053418123398725300125121412441337867955695316554082171687348464505504037764250928142123946948297257) (908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (429495058441 : Int) * 908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000 ≤ (355010028187154412845479008000601791823143181011865012584992310786919641697136639919272825151902106912594255600641879099513124327287028502364369663020506609396898491661783 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (355010028187154412845479008000601791823143181011865012584992310786919641697136639919272825151902106912594255600641879099513124327287028502364369663020506609396898491661783 : Int) * 1099511627776 < ((429495058441 : Int)+1) * 908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) / ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2))))) + ((q11EdgeS005G007082P04LogK : Rat) * L2.lo))) = N3.frac (429495058441) 1099511627776 := root129_rdn_cert (429495058441 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((429495058532 : Int)-1) * 908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000 < (355010028261402545212260361157291265921196773064258986009710315935885157053418123398725300125121412441337867955695316554082171687348464505504037764250928142123946948297257 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (355010028261402545212260361157291265921196773064258986009710315935885157053418123398725300125121412441337867955695316554082171687348464505504037764250928142123946948297257 : Int) * 1099511627776 ≤ (429495058532 : Int) * 908829208385793250390304130446233878722748244083188659377482422704383131323198321574873073588299651007526612049211713455426895614211109257504999604224000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) / ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2))))) + ((q11EdgeS005G007082P04LogUp - q11EdgeS005G007082P04LogDown) / q11EdgeS005G007082P04LogDown)) + ((q11EdgeS005G007082P04LogK : Rat) * L2.hi))) = N3.frac (429495058532) 1099511627776 := root129_rup_cert (429495058532 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G007082P04LogPositive.lo = N3.frac (429495058441) (1099511627776) := by simp only [q11EdgeS005G007082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G007082P04LogPositive.hi = N3.frac (107373764633) (274877906944) := by simp only [q11EdgeS005G007082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (429495058441 : Int) * 1099511627776 = (429495058441 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) / ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2))))) + ((q11EdgeS005G007082P04LogK : Rat) * L2.lo))) = q11EdgeS005G007082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (429495058532 : Int) * 274877906944 = (107373764633 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G007082P04LogY * q11EdgeS005G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P04LogY) * q11EdgeS005G007082P04LogP6) / ((1 : Rat) - (q11EdgeS005G007082P04LogY ^ 2))))) + ((q11EdgeS005G007082P04LogUp - q11EdgeS005G007082P04LogDown) / q11EdgeS005G007082P04LogDown)) + ((q11EdgeS005G007082P04LogK : Rat) * L2.hi))) = q11EdgeS005G007082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G007082P04LogValue : QI := ⟨((429495058441 : Rat) / 1099511627776), ((107373764633 : Rat) / 274877906944)⟩
theorem q11EdgeS005G007082P04LogValue_exact : logI q11EdgeS005G007082P04LogArgument = q11EdgeS005G007082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082P04LogArgument q11EdgeS005G007082P04LogK q11EdgeS005G007082P04LogPositive q11EdgeS005G007082P04LogValue q11EdgeS005G007082P04LogK_exact q11EdgeS005G007082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P04LogArgument = N3.frac (22527174625104195236396834809331089481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (22527174625104195236396834809331089481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P04LogPositive.lo = N3.frac (429495058441) (1099511627776) := by simp only [q11EdgeS005G007082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082P04LogPositive.hi = N3.frac (107373764633) (274877906944) := by simp only [q11EdgeS005G007082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082P04LogValue.lo = N3.frac (429495058441) (1099511627776) := by simp only [q11EdgeS005G007082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082P04LogValue.hi = N3.frac (107373764633) (274877906944) := by simp only [q11EdgeS005G007082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (429495058441 : Int) * 1099511627776 = (429495058441 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P04LogPositive.lo = q11EdgeS005G007082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (107373764633 : Int) * 274877906944 = (107373764633 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082P04LogPositive.hi = q11EdgeS005G007082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082P04AtanMagnitude : Rat := ((1598651341538766691 : Rat) / 4468947137000000000)
def q11EdgeS005G007082P04AtanReduced : Rat := ((1598651341538766691 : Rat) / 4468947137000000000)
def q11EdgeS005G007082P04AtanRatio : Rat := ((1925658229155066764 : Rat) / 19474439889538766691)
def q11EdgeS005G007082P04AtanDown : Rat := ((108721155837 : Rat) / 1099511627776)
def q11EdgeS005G007082P04AtanUp : Rat := ((54360577919 : Rat) / 549755813888)
def q11EdgeS005G007082P04AtanIndex : Nat := 1
theorem q11EdgeS005G007082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082P04AtanArgument = q11EdgeS005G007082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082P04AtanArgument = N3.frac (1598651341538766691) (4468947137000000000) := by simp only [q11EdgeS005G007082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4468947137000000000 ≤ (1598651341538766691 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P04AtanMagnitude = N3.frac (1598651341538766691) (4468947137000000000) := by simp only [q11EdgeS005G007082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1598651341538766691 : Int) * 4468947137000000000 = (1598651341538766691 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P04AtanArgument = q11EdgeS005G007082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082P04AtanMagnitude = q11EdgeS005G007082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G007082P04AtanMagnitude = N3.frac (1598651341538766691) (4468947137000000000) := by simp only [q11EdgeS005G007082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1598651341538766691 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P04AtanReduced = N3.frac (1598651341538766691) (4468947137000000000) := by simp only [q11EdgeS005G007082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1598651341538766691 : Int) * 4468947137000000000 = (1598651341538766691 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P04AtanMagnitude = q11EdgeS005G007082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P04AtanIndex_exact : atIdx q11EdgeS005G007082P04AtanReduced = q11EdgeS005G007082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G007082P04AtanReduced = N3.frac (1598651341538766691) (4468947137000000000) := by simp only [q11EdgeS005G007082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 4468947137000000000 ≤ (1598651341538766691 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1598651341538766691 : Int) * 8 < (3 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G007082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G007082P04AtanIndex]
theorem q11EdgeS005G007082P04AtanRatio_exact : (q11EdgeS005G007082P04AtanReduced - (q11EdgeS005G007082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082P04AtanReduced * ((q11EdgeS005G007082P04AtanIndex : Rat) / 4)) = q11EdgeS005G007082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G007082P04AtanReduced = N3.frac (1598651341538766691) (4468947137000000000) := by simp only [q11EdgeS005G007082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G007082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G007082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1598651341538766691 : Int) * 4 - (1 : Int) * 4468947137000000000) * (4468947137000000000 : Int) = (481414557288766691 : Int) * 4468947137000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082P04AtanReduced - ((q11EdgeS005G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (481414557288766691) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1598651341538766691 : Int) * (1 : Int) * (17875788548000000000 : Int) = (1598651341538766691 : Int) * 4468947137000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P04AtanReduced * ((q11EdgeS005G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1598651341538766691) (17875788548000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 17875788548000000000 + (1598651341538766691 : Int) * 1) * (17875788548000000000 : Int) = (19474439889538766691 : Int) * 1 * 17875788548000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082P04AtanReduced * ((q11EdgeS005G007082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19474439889538766691) (17875788548000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19474439889538766691 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19474439889538766691 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (481414557288766691 : Int) * 17875788548000000000 * (19474439889538766691 : Int) = (1925658229155066764 : Int) * 4468947137000000000 * (19474439889538766691 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082P04AtanReduced - ((q11EdgeS005G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P04AtanReduced * ((q11EdgeS005G007082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1925658229155066764) (19474439889538766691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082P04AtanRatio = N3.frac (1925658229155066764) (19474439889538766691) := by simp only [q11EdgeS005G007082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (19474439889538766691 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (19474439889538766691 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1925658229155066764 : Int) * 19474439889538766691 = (1925658229155066764 : Int) * 19474439889538766691 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082P04AtanReduced - ((q11EdgeS005G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P04AtanReduced * ((q11EdgeS005G007082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082P04AtanDown_exact : rdn q11EdgeS005G007082P04AtanRatio = q11EdgeS005G007082P04AtanDown := by
  have hBridge1 : q11EdgeS005G007082P04AtanRatio = N3.frac (1925658229155066764) (19474439889538766691) := by simp only [q11EdgeS005G007082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (19474439889538766691 : Nat) := by decide +kernel
  have hInt3 : (108721155837 : Int) * 19474439889538766691 ≤ (1925658229155066764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1925658229155066764 : Int) * 1099511627776 < ((108721155837 : Int)+1) * 19474439889538766691 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082P04AtanRatio) = N3.frac (108721155837) 1099511627776 := root129_rdn_cert (108721155837 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108721155837 : Int) * 1099511627776 = (108721155837 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082P04AtanRatio) = q11EdgeS005G007082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082P04AtanUp_exact : rup q11EdgeS005G007082P04AtanRatio = q11EdgeS005G007082P04AtanUp := by
  have hBridge1 : q11EdgeS005G007082P04AtanRatio = N3.frac (1925658229155066764) (19474439889538766691) := by simp only [q11EdgeS005G007082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (19474439889538766691 : Nat) := by decide +kernel
  have hInt3 : ((108721155838 : Int)-1) * 19474439889538766691 < (1925658229155066764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1925658229155066764 : Int) * 1099511627776 ≤ (108721155838 : Int) * 19474439889538766691 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082P04AtanRatio) = N3.frac (108721155838) 1099511627776 := root129_rup_cert (108721155838 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P04AtanUp = N3.frac (54360577919) (549755813888) := by simp only [q11EdgeS005G007082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108721155838 : Int) * 549755813888 = (54360577919 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082P04AtanRatio) = q11EdgeS005G007082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082P04AtanH0 : Rat := ((141563560224739045846577963115002422081270044344107936547189701026567507484677795519815261652309010241352234167943884982451 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G007082P04AtanH1 : Rat := ((116794870689491943297532311476754145343778948630368014683124227406054937029537314866965582520461423 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G007082P04AtanH2 : Rat := ((19300606612086346187923096301033573011334260872186467680850619575420147651 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G007082P04AtanH3 : Rat := ((15955238410348762917816966002651345215586546955831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G007082P04AtanH4 : Rat := ((13191801408222121769232815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G007082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P04AtanP1 : Rat := ((11820289726533239170569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G007082P04AtanP2 : Rat := ((139719249219187238055039368561217115075783761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G007082P04AtanP3 : Rat := ((1651522006144496208618460874430461213047871410890077444293239330009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G007082P04AtanP4 : Rat := ((19521468602373353630911687807811430044093929181826879481757706874191608430282208431305121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G007082P04AtanP5 : Rat := ((230749414767474942865448562163007182061496434922790263342906416989328647863697138512890211413993567336202183849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G007082P04AtanP6 : Rat := ((2727524936779541372654789138248928586841653396240747687554170301298553771005908393050503220449228379063556848135355738656127207940081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G007082P04AtanH6_exact : hsum (-q11EdgeS005G007082P04AtanDown ^ 2) 6 0 = q11EdgeS005G007082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge8 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (-11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082P04AtanH5_exact : hsum (-q11EdgeS005G007082P04AtanDown ^ 2) 5 1 = q11EdgeS005G007082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge8 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (-11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-11820289726533239170569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH6)) = q11EdgeS005G007082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P04AtanDown ^ 2) 5 0 q11EdgeS005G007082P04AtanH6 q11EdgeS005G007082P04AtanH5 q11EdgeS005G007082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_22c55a2750c8a107 : q11EdgeS005G007082P04AtanH4 = N3.frac (13191801408222121769232815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanH4_exact : hsum (-q11EdgeS005G007082P04AtanDown ^ 2) 4 2 = q11EdgeS005G007082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge8 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (-11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P04AtanH4 = N3.frac (13191801408222121769232815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22c55a2750c8a107
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11820289726533239170569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11820289726533239170569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH5) = N3.frac (-11820289726533239170569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11820289726533239170569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13191801408222121769232815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH5)) = N3.frac (13191801408222121769232815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13191801408222121769232815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13191801408222121769232815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH5)) = q11EdgeS005G007082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P04AtanDown ^ 2) 4 1 q11EdgeS005G007082P04AtanH5 q11EdgeS005G007082P04AtanH4 q11EdgeS005G007082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5eae28791fc3d59d : q11EdgeS005G007082P04AtanH3 = N3.frac (15955238410348762917816966002651345215586546955831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanH3_exact : hsum (-q11EdgeS005G007082P04AtanDown ^ 2) 3 3 = q11EdgeS005G007082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge8 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (-11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P04AtanH3 = N3.frac (15955238410348762917816966002651345215586546955831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eae28791fc3d59d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P04AtanH4 = N3.frac (13191801408222121769232815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22c55a2750c8a107
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11820289726533239170569 : Int) * (13191801408222121769232815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-17325657184452740346223879603966857232673002415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH4) = N3.frac (-17325657184452740346223879603966857232673002415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-17325657184452740346223879603966857232673002415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15955238410348762917816966002651345215586546955831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH4)) = N3.frac (15955238410348762917816966002651345215586546955831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15955238410348762917816966002651345215586546955831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15955238410348762917816966002651345215586546955831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH4)) = q11EdgeS005G007082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P04AtanDown ^ 2) 3 2 q11EdgeS005G007082P04AtanH4 q11EdgeS005G007082P04AtanH3 q11EdgeS005G007082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_017e81f888e9a9b1 : q11EdgeS005G007082P04AtanH2 = N3.frac (19300606612086346187923096301033573011334260872186467680850619575420147651) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanH2_exact : hsum (-q11EdgeS005G007082P04AtanDown ^ 2) 2 4 = q11EdgeS005G007082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge8 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (-11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P04AtanH2 = N3.frac (19300606612086346187923096301033573011334260872186467680850619575420147651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_017e81f888e9a9b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P04AtanH3 = N3.frac (15955238410348762917816966002651345215586546955831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eae28791fc3d59d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11820289726533239170569 : Int) * (15955238410348762917816966002651345215586546955831 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-26942220095176287498635241427706132553612398689068171697409727759733977 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH3) = N3.frac (-26942220095176287498635241427706132553612398689068171697409727759733977) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-26942220095176287498635241427706132553612398689068171697409727759733977 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19300606612086346187923096301033573011334260872186467680850619575420147651 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH3)) = N3.frac (19300606612086346187923096301033573011334260872186467680850619575420147651) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19300606612086346187923096301033573011334260872186467680850619575420147651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19300606612086346187923096301033573011334260872186467680850619575420147651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH3)) = q11EdgeS005G007082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P04AtanDown ^ 2) 2 3 q11EdgeS005G007082P04AtanH3 q11EdgeS005G007082P04AtanH2 q11EdgeS005G007082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1a9b909ce88054c3 : q11EdgeS005G007082P04AtanH1 = N3.frac (116794870689491943297532311476754145343778948630368014683124227406054937029537314866965582520461423) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanH1_exact : hsum (-q11EdgeS005G007082P04AtanDown ^ 2) 1 5 = q11EdgeS005G007082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge8 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (-11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P04AtanH1 = N3.frac (116794870689491943297532311476754145343778948630368014683124227406054937029537314866965582520461423) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a9b909ce88054c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P04AtanH2 = N3.frac (19300606612086346187923096301033573011334260872186467680850619575420147651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_017e81f888e9a9b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-11820289726533239170569 : Int) * (19300606612086346187923096301033573011334260872186467680850619575420147651 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-228138762052703744731294120857073653123266699749295887987687008055715962799305128099110753683419 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH2) = N3.frac (-228138762052703744731294120857073653123266699749295887987687008055715962799305128099110753683419) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-228138762052703744731294120857073653123266699749295887987687008055715962799305128099110753683419 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116794870689491943297532311476754145343778948630368014683124227406054937029537314866965582520461423 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH2)) = N3.frac (116794870689491943297532311476754145343778948630368014683124227406054937029537314866965582520461423) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116794870689491943297532311476754145343778948630368014683124227406054937029537314866965582520461423 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116794870689491943297532311476754145343778948630368014683124227406054937029537314866965582520461423 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH2)) = q11EdgeS005G007082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P04AtanDown ^ 2) 1 4 q11EdgeS005G007082P04AtanH2 q11EdgeS005G007082P04AtanH1 q11EdgeS005G007082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3ef1be4003e690dd : q11EdgeS005G007082P04AtanH0 = N3.frac (141563560224739045846577963115002422081270044344107936547189701026567507484677795519815261652309010241352234167943884982451) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanH0_exact : hsum (-q11EdgeS005G007082P04AtanDown ^ 2) 0 6 = q11EdgeS005G007082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge8 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (-11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P04AtanH0 = N3.frac (141563560224739045846577963115002422081270044344107936547189701026567507484677795519815261652309010241352234167943884982451) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ef1be4003e690dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P04AtanH1 = N3.frac (116794870689491943297532311476754145343778948630368014683124227406054937029537314866965582520461423) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a9b909ce88054c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-11820289726533239170569 : Int) * (116794870689491943297532311476754145343778948630368014683124227406054937029537314866965582520461423 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-460183070040926584497591345163231006863774261499356658496563583168111726248470184815232778098570487622440290557227153229 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH1) = N3.frac (-460183070040926584497591345163231006863774261499356658496563583168111726248470184815232778098570487622440290557227153229) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-460183070040926584497591345163231006863774261499356658496563583168111726248470184815232778098570487622440290557227153229 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141563560224739045846577963115002422081270044344107936547189701026567507484677795519815261652309010241352234167943884982451 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH1)) = N3.frac (141563560224739045846577963115002422081270044344107936547189701026567507484677795519815261652309010241352234167943884982451) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141563560224739045846577963115002422081270044344107936547189701026567507484677795519815261652309010241352234167943884982451 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141563560224739045846577963115002422081270044344107936547189701026567507484677795519815261652309010241352234167943884982451 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P04AtanDown ^ 2)) * q11EdgeS005G007082P04AtanH1)) = q11EdgeS005G007082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P04AtanDown ^ 2) 0 5 q11EdgeS005G007082P04AtanH1 q11EdgeS005G007082P04AtanH0 q11EdgeS005G007082P04AtanH1_exact hBridge33
theorem q11EdgeS005G007082P04AtanP0_exact : (q11EdgeS005G007082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G007082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a8b4651878f016c : q11EdgeS005G007082P04AtanP1 = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanP1_exact : (q11EdgeS005G007082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G007082P04AtanP1 = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a8b4651878f016c
  have hBridge2 : q11EdgeS005G007082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge10 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11820289726533239170569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P04AtanP0 * (q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11820289726533239170569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11820289726533239170569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P04AtanP0 * (q11EdgeS005G007082P04AtanDown ^ 2)) = q11EdgeS005G007082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04AtanDown ^ 2) 0 q11EdgeS005G007082P04AtanP0 q11EdgeS005G007082P04AtanP1 q11EdgeS005G007082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7b5bf1da1bee5f84 : q11EdgeS005G007082P04AtanP2 = N3.frac (139719249219187238055039368561217115075783761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanP2_exact : (q11EdgeS005G007082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G007082P04AtanP2 = N3.frac (139719249219187238055039368561217115075783761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b5bf1da1bee5f84
  have hBridge2 : q11EdgeS005G007082P04AtanP1 = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a8b4651878f016c
  have hBridge3 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge10 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11820289726533239170569 : Int) * (11820289726533239170569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (139719249219187238055039368561217115075783761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P04AtanP1 * (q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (139719249219187238055039368561217115075783761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139719249219187238055039368561217115075783761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (139719249219187238055039368561217115075783761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P04AtanP1 * (q11EdgeS005G007082P04AtanDown ^ 2)) = q11EdgeS005G007082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04AtanDown ^ 2) 1 q11EdgeS005G007082P04AtanP1 q11EdgeS005G007082P04AtanP2 q11EdgeS005G007082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8fae8078aaa2902 : q11EdgeS005G007082P04AtanP3 = N3.frac (1651522006144496208618460874430461213047871410890077444293239330009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanP3_exact : (q11EdgeS005G007082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G007082P04AtanP3 = N3.frac (1651522006144496208618460874430461213047871410890077444293239330009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8fae8078aaa2902
  have hBridge2 : q11EdgeS005G007082P04AtanP2 = N3.frac (139719249219187238055039368561217115075783761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b5bf1da1bee5f84
  have hBridge3 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge10 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139719249219187238055039368561217115075783761 : Int) * (11820289726533239170569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1651522006144496208618460874430461213047871410890077444293239330009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P04AtanP2 * (q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (1651522006144496208618460874430461213047871410890077444293239330009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1651522006144496208618460874430461213047871410890077444293239330009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1651522006144496208618460874430461213047871410890077444293239330009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P04AtanP2 * (q11EdgeS005G007082P04AtanDown ^ 2)) = q11EdgeS005G007082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04AtanDown ^ 2) 2 q11EdgeS005G007082P04AtanP2 q11EdgeS005G007082P04AtanP3 q11EdgeS005G007082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7543bb939cd45875 : q11EdgeS005G007082P04AtanP4 = N3.frac (19521468602373353630911687807811430044093929181826879481757706874191608430282208431305121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanP4_exact : (q11EdgeS005G007082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G007082P04AtanP4 = N3.frac (19521468602373353630911687807811430044093929181826879481757706874191608430282208431305121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7543bb939cd45875
  have hBridge2 : q11EdgeS005G007082P04AtanP3 = N3.frac (1651522006144496208618460874430461213047871410890077444293239330009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8fae8078aaa2902
  have hBridge3 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge10 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1651522006144496208618460874430461213047871410890077444293239330009 : Int) * (11820289726533239170569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (19521468602373353630911687807811430044093929181826879481757706874191608430282208431305121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P04AtanP3 * (q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (19521468602373353630911687807811430044093929181826879481757706874191608430282208431305121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19521468602373353630911687807811430044093929181826879481757706874191608430282208431305121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (19521468602373353630911687807811430044093929181826879481757706874191608430282208431305121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P04AtanP3 * (q11EdgeS005G007082P04AtanDown ^ 2)) = q11EdgeS005G007082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04AtanDown ^ 2) 3 q11EdgeS005G007082P04AtanP3 q11EdgeS005G007082P04AtanP4 q11EdgeS005G007082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e146c63380c73cb4 : q11EdgeS005G007082P04AtanP5 = N3.frac (230749414767474942865448562163007182061496434922790263342906416989328647863697138512890211413993567336202183849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanP5_exact : (q11EdgeS005G007082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G007082P04AtanP5 = N3.frac (230749414767474942865448562163007182061496434922790263342906416989328647863697138512890211413993567336202183849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e146c63380c73cb4
  have hBridge2 : q11EdgeS005G007082P04AtanP4 = N3.frac (19521468602373353630911687807811430044093929181826879481757706874191608430282208431305121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7543bb939cd45875
  have hBridge3 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge10 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19521468602373353630911687807811430044093929181826879481757706874191608430282208431305121 : Int) * (11820289726533239170569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (230749414767474942865448562163007182061496434922790263342906416989328647863697138512890211413993567336202183849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P04AtanP4 * (q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (230749414767474942865448562163007182061496434922790263342906416989328647863697138512890211413993567336202183849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230749414767474942865448562163007182061496434922790263342906416989328647863697138512890211413993567336202183849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (230749414767474942865448562163007182061496434922790263342906416989328647863697138512890211413993567336202183849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P04AtanP4 * (q11EdgeS005G007082P04AtanDown ^ 2)) = q11EdgeS005G007082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04AtanDown ^ 2) 4 q11EdgeS005G007082P04AtanP4 q11EdgeS005G007082P04AtanP5 q11EdgeS005G007082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c4b406450f107965 : q11EdgeS005G007082P04AtanP6 = N3.frac (2727524936779541372654789138248928586841653396240747687554170301298553771005908393050503220449228379063556848135355738656127207940081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanP6_exact : (q11EdgeS005G007082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G007082P04AtanP6 = N3.frac (2727524936779541372654789138248928586841653396240747687554170301298553771005908393050503220449228379063556848135355738656127207940081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c4b406450f107965
  have hBridge2 : q11EdgeS005G007082P04AtanP5 = N3.frac (230749414767474942865448562163007182061496434922790263342906416989328647863697138512890211413993567336202183849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e146c63380c73cb4
  have hBridge3 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108721155837 : Int) * (108721155837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11820289726533239170569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P04AtanDown ^ 2) = (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanDown) := pow_two q11EdgeS005G007082P04AtanDown
  have hBridge10 : (q11EdgeS005G007082P04AtanDown ^ 2) = N3.frac (11820289726533239170569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (230749414767474942865448562163007182061496434922790263342906416989328647863697138512890211413993567336202183849 : Int) * (11820289726533239170569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2727524936779541372654789138248928586841653396240747687554170301298553771005908393050503220449228379063556848135355738656127207940081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P04AtanP5 * (q11EdgeS005G007082P04AtanDown ^ 2)) = N3.frac (2727524936779541372654789138248928586841653396240747687554170301298553771005908393050503220449228379063556848135355738656127207940081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2727524936779541372654789138248928586841653396240747687554170301298553771005908393050503220449228379063556848135355738656127207940081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2727524936779541372654789138248928586841653396240747687554170301298553771005908393050503220449228379063556848135355738656127207940081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P04AtanP5 * (q11EdgeS005G007082P04AtanDown ^ 2)) = q11EdgeS005G007082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P04AtanDown ^ 2) 5 q11EdgeS005G007082P04AtanP5 q11EdgeS005G007082P04AtanP6 q11EdgeS005G007082P04AtanP5_exact hBridge19
def q11EdgeS005G007082P04AtanSeries : QI := ⟨((241884780131506010811376511808296698581000537078040354464934664366319723488284542574160953552350412356918290074302280768483899615836742962746994333345367854421 : Rat) / (715 * 2 ^ 520)), ((241884780133770680387859546583688417524536084023891314651459016109507897891234422271297114282387776121537277235293679930179204932161493420981913874856899637931 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G007082P04AtanShifted : QI := ⟨((80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173 : Rat) / (68187713623046875 * 2 ^ 520)), ((80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G007082P04AtanPositive : QI := ⟨((80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173 : Rat) / (68187713623046875 * 2 ^ 520)), ((80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G007082P04AtanValue : QI := ⟨((377725767945 : Rat) / 1099511627776), ((377725767947 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_80a847b06d4bba6b : q11EdgeS005G007082P04AtanSeries.lo = N3.frac (241884780131506010811376511808296698581000537078040354464934664366319723488284542574160953552350412356918290074302280768483899615836742962746994333345367854421) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7f1bc819f5b302b : q11EdgeS005G007082P04AtanSeries.hi = N3.frac (241884780133770680387859546583688417524536084023891314651459016109507897891234422271297114282387776121537277235293679930179204932161493420981913874856899637931) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanSeries_exact : atser q11EdgeS005G007082P04AtanRatio = q11EdgeS005G007082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082P04AtanRatio q11EdgeS005G007082P04AtanDown q11EdgeS005G007082P04AtanUp q11EdgeS005G007082P04AtanH0 q11EdgeS005G007082P04AtanP6 q11EdgeS005G007082P04AtanSeries
    q11EdgeS005G007082P04AtanDown_exact q11EdgeS005G007082P04AtanUp_exact q11EdgeS005G007082P04AtanH0_exact q11EdgeS005G007082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P04AtanDown = N3.frac (108721155837) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P04AtanUp = N3.frac (54360577919) (549755813888) := by simp only [q11EdgeS005G007082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P04AtanH0 = N3.frac (141563560224739045846577963115002422081270044344107936547189701026567507484677795519815261652309010241352234167943884982451) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ef1be4003e690dd
  have hBridge7 : q11EdgeS005G007082P04AtanP6 = N3.frac (2727524936779541372654789138248928586841653396240747687554170301298553771005908393050503220449228379063556848135355738656127207940081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c4b406450f107965
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (108721155837 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G007082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (108721155837 : Int) * (141563560224739045846577963115002422081270044344107936547189701026567507484677795519815261652309010241352234167943884982451 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (15390953892034388546144490320996216283730210370015659422095519189710884858442318496443455483551618013329285232581143149048259181216487 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanH0) = N3.frac (15390953892034388546144490320996216283730210370015659422095519189710884858442318496443455483551618013329285232581143149048259181216487) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (108721155837 : Int) * (2727524936779541372654789138248928586841653396240747687554170301298553771005908393050503220449228379063556848135355738656127207940081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (296539663700912090489790220303936702188295586535430639307974334706717308000257378648590008441730923746571872213632554131865051129349250159402797 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanP6) = N3.frac (296539663700912090489790220303936702188295586535430639307974334706717308000257378648590008441730923746571872213632554131865051129349250159402797) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (296539663700912090489790220303936702188295586535430639307974334706717308000257378648590008441730923746571872213632554131865051129349250159402797 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (296539663700912090489790220303936702188295586535430639307974334706717308000257378648590008441730923746571872213632554131865051129349250159402797 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanP6) / (13 : Rat)) = N3.frac (296539663700912090489790220303936702188295586535430639307974334706717308000257378648590008441730923746571872213632554131865051129349250159402797) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((15390953892034388546144490320996216283730210370015659422095519189710884858442318496443455483551618013329285232581143149048259181216487 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (296539663700912090489790220303936702188295586535430639307974334706717308000257378648590008441730923746571872213632554131865051129349250159402797 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (241884780131506010811376511808296698581000537078040354464934664366319723488284542574160953552350412356918290074302280768483899615836742962746994333345367854421 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanH0) - ((q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanP6) / (13 : Rat))) = N3.frac (241884780131506010811376511808296698581000537078040354464934664366319723488284542574160953552350412356918290074302280768483899615836742962746994333345367854421) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((15390953892034388546144490320996216283730210370015659422095519189710884858442318496443455483551618013329285232581143149048259181216487 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (296539663700912090489790220303936702188295586535430639307974334706717308000257378648590008441730923746571872213632554131865051129349250159402797 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (241884780131538630174383612138250575505233970115281066979453561736643600665102281478040981864001757257846880475914403674427399196791248118371222750862902162091 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanH0) + ((q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanP6) / (13 : Rat))) = N3.frac (241884780131538630174383612138250575505233970115281066979453561736643600665102281478040981864001757257846880475914403674427399196791248118371222750862902162091) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((54360577919 : Int) * 1099511627776 - (108721155837 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G007082P04AtanUp - q11EdgeS005G007082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((241884780131538630174383612138250575505233970115281066979453561736643600665102281478040981864001757257846880475914403674427399196791248118371222750862902162091 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (241884780133770680387859546583688417524536084023891314651459016109507897891234422271297114282387776121537277235293679930179204932161493420981913874856899637931 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanH0) + ((q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P04AtanUp - q11EdgeS005G007082P04AtanDown)) = N3.frac (241884780133770680387859546583688417524536084023891314651459016109507897891234422271297114282387776121537277235293679930179204932161493420981913874856899637931) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G007082P04AtanSeries.lo = N3.frac (241884780131506010811376511808296698581000537078040354464934664366319723488284542574160953552350412356918290074302280768483899615836742962746994333345367854421) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80a847b06d4bba6b
  have hBridge52 : q11EdgeS005G007082P04AtanSeries.hi = N3.frac (241884780133770680387859546583688417524536084023891314651459016109507897891234422271297114282387776121537277235293679930179204932161493420981913874856899637931) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7f1bc819f5b302b
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (241884780131506010811376511808296698581000537078040354464934664366319723488284542574160953552350412356918290074302280768483899615836742962746994333345367854421 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (241884780131506010811376511808296698581000537078040354464934664366319723488284542574160953552350412356918290074302280768483899615836742962746994333345367854421 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanH0) - ((q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanP6) / (13 : Rat))) = q11EdgeS005G007082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (241884780133770680387859546583688417524536084023891314651459016109507897891234422271297114282387776121537277235293679930179204932161493420981913874856899637931 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (241884780133770680387859546583688417524536084023891314651459016109507897891234422271297114282387776121537277235293679930179204932161493420981913874856899637931 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanH0) + ((q11EdgeS005G007082P04AtanDown * q11EdgeS005G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P04AtanUp - q11EdgeS005G007082P04AtanDown)) = q11EdgeS005G007082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_55856ce668ac66dd : q11EdgeS005G007082P04AtanShifted.lo = N3.frac (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27c76c9d27120f31 : q11EdgeS005G007082P04AtanShifted.hi = N3.frac (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanShifted_exact : atanS q11EdgeS005G007082P04AtanReduced = q11EdgeS005G007082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082P04AtanReduced q11EdgeS005G007082P04AtanRatio q11EdgeS005G007082P04AtanIndex q11EdgeS005G007082P04AtanSeries q11EdgeS005G007082P04AtanShifted
    q11EdgeS005G007082P04AtanIndex_exact q11EdgeS005G007082P04AtanRatio_exact q11EdgeS005G007082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P04AtanSeries.lo = N3.frac (241884780131506010811376511808296698581000537078040354464934664366319723488284542574160953552350412356918290074302280768483899615836742962746994333345367854421) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80a847b06d4bba6b
  have hBridge9 : q11EdgeS005G007082P04AtanSeries.hi = N3.frac (241884780133770680387859546583688417524536084023891314651459016109507897891234422271297114282387776121537277235293679930179204932161493420981913874856899637931) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7f1bc819f5b302b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (241884780131506010811376511808296698581000537078040354464934664366319723488284542574160953552350412356918290074302280768483899615836742962746994333345367854421 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G007082P04AtanSeries.lo) = N3.frac (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (241884780133770680387859546583688417524536084023891314651459016109507897891234422271297114282387776121537277235293679930179204932161493420981913874856899637931 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G007082P04AtanSeries.hi) = N3.frac (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082P04AtanShifted.lo = N3.frac (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55856ce668ac66dd
  have hBridge21 : q11EdgeS005G007082P04AtanShifted.hi = N3.frac (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27c76c9d27120f31
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G007082P04AtanSeries.lo) = q11EdgeS005G007082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G007082P04AtanSeries.hi) = q11EdgeS005G007082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8d4c3c4ea76dad1f : q11EdgeS005G007082P04AtanPositive.lo = N3.frac (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_881f88690828e240 : q11EdgeS005G007082P04AtanPositive.hi = N3.frac (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P04AtanPositive_exact : atanP q11EdgeS005G007082P04AtanMagnitude = q11EdgeS005G007082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082P04AtanMagnitude q11EdgeS005G007082P04AtanReduced q11EdgeS005G007082P04AtanShifted q11EdgeS005G007082P04AtanPositive
    q11EdgeS005G007082P04AtanReduced_exact q11EdgeS005G007082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P04AtanMagnitude = N3.frac (1598651341538766691) (4468947137000000000) := by simp only [q11EdgeS005G007082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1598651341538766691 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P04AtanShifted.lo = N3.frac (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55856ce668ac66dd
  have hBridge10 : q11EdgeS005G007082P04AtanShifted.hi = N3.frac (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27c76c9d27120f31
  have hBridge11 : q11EdgeS005G007082P04AtanPositive.lo = N3.frac (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d4c3c4ea76dad1f
  have hBridge12 : q11EdgeS005G007082P04AtanPositive.hi = N3.frac (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_881f88690828e240
  have hInt13 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G007082P04AtanShifted.lo = q11EdgeS005G007082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G007082P04AtanShifted.hi = q11EdgeS005G007082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G007082P04AtanValue_exact : atanI q11EdgeS005G007082P04AtanArgument = q11EdgeS005G007082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082P04AtanArgument q11EdgeS005G007082P04AtanMagnitude q11EdgeS005G007082P04AtanPositive q11EdgeS005G007082P04AtanValue
    q11EdgeS005G007082P04AtanMagnitude_exact q11EdgeS005G007082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P04AtanArgument = N3.frac (1598651341538766691) (4468947137000000000) := by simp only [q11EdgeS005G007082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4468947137000000000 ≤ (1598651341538766691 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P04AtanPositive.lo = N3.frac (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d4c3c4ea76dad1f
  have hBridge10 : q11EdgeS005G007082P04AtanPositive.hi = N3.frac (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_881f88690828e240
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (377725767945 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47114802460995107519462767068505412048941626701139061229703829494351881315821897877703345852176204239628192012976285346583292133171647145685704700967021722477383137254965248 rfl
  have hInt13 : (80404556367630753321626913895407484324139061864462400445838472907863691310933669394069825510112793447348549924047140856173302038405053212897273375641741317095382238878735173 : Int) * 1099511627776 < ((377725767945 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 186932626003579036186480296254667927334548279590940071218351503324521685127112332796450465749125942996660205902144259730575741709859158457627285021673362277522616862745034751 rfl
  have hBridge14 : (rdn q11EdgeS005G007082P04AtanPositive.lo) = N3.frac (377725767945) 1099511627776 := root129_rdn_cert (377725767945 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((377725767947 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50535191094124169173376078232530645373989687918249144461916075776962057710106573798333621300284219625996644893188339182953202341649766495120858005327387859168357882282377215 rfl
  have hInt17 : (80404556367846729043118857741383847018855287108716909068663332334628240353698993135072273030003262792621245208324516951802428794974883084240071776800200902651030129945109691 : Int) * 1099511627776 ≤ (377725767947 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 183512237370449974532566985090642694009500218373829987986139257041911508732827656875820190301017927610291753021932205894205831501381039108192131717312996140831642117717622784 rfl
  have hBridge18 : (rup q11EdgeS005G007082P04AtanPositive.hi) = N3.frac (377725767947) 1099511627776 := root129_rup_cert (377725767947 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082P04AtanValue.lo = N3.frac (377725767945) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082P04AtanValue.hi = N3.frac (377725767947) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (377725767945 : Int) * 1099511627776 = (377725767945 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082P04AtanPositive.lo) = q11EdgeS005G007082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (377725767947 : Int) * 1099511627776 = (377725767947 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082P04AtanPositive.hi) = q11EdgeS005G007082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082P04 : EV := ⟨⟨((70080458085 : Rat) / 1099511627776), ((70080458107 : Rat) / 1099511627776)⟩, ⟨((429495058441 : Rat) / 2199023255552), ((107373764633 : Rat) / 549755813888)⟩, ⟨((377725767945 : Rat) / 1099511627776), ((377725767947 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082P04AtU_exact : edge q11EdgeS005G007082P04U q11EdgeS005G007082Y = q11EdgeS005G007082P04 := by
  refine q11Edge082_exact q11EdgeS005G007082P04U q11EdgeS005G007082Y q11EdgeS005G007082P04LogArgument q11EdgeS005G007082P04AtanArgument q11EdgeS005G007082P04LogValue q11EdgeS005G007082P04AtanValue q11EdgeS005G007082P04
    q11EdgeS005G007082P04LogArgument_exact q11EdgeS005G007082P04AtanArgument_exact q11EdgeS005G007082P04LogValue_exact q11EdgeS005G007082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P04U = N3.frac (1598651341538766691) (3904186467964045000) := by simp only [q11EdgeS005G007082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 3904186467964045000 ≤ (1598651341538766691 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082P04LogValue.lo = N3.frac (429495058441) (1099511627776) := by simp only [q11EdgeS005G007082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082P04LogValue.hi = N3.frac (107373764633) (274877906944) := by simp only [q11EdgeS005G007082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (429495058441 : Int) * (2199023255552 : Int) = (429495058441 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.lo) = N3.frac (429495058441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (107373764633 : Int) * (549755813888 : Int) = (107373764633 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.hi) = N3.frac (107373764633) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082P04AtanValue.lo = N3.frac (377725767945) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082P04AtanValue.hi = N3.frac (377725767947) (1099511627776) := by simp only [q11EdgeS005G007082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((429495058441 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1769528197111 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1769528197111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1598651341538766691 : Int) * (-1769528197111 : Int) * (8585396837064358389182627840000 : Int) = (-2828858626202175327239689229701 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2828858626202175327239689229701) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (377725767945 : Int) * (13414682557913059983097856 : Int) = (5275114028840419135828125 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082P04AtanValue.lo) = N3.frac (5275114028840419135828125) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2828858626202175327239689229701 : Int) * 13414682557913059983097856 + (5275114028840419135828125 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (547214352255692919690310770299 : Int) * 8585396837064358389182627840000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P04AtanValue.lo)) = N3.frac (547214352255692919690310770299) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((107373764633 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-442382049255 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.hi) - (1 : Rat)) = N3.frac (-442382049255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (429269841853217919459131392000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1598651341538766691 : Int) * (-442382049255 : Int) * (429269841853217919459131392000 : Int) = (-141442931302834902757983073041 : Int) * 3904186467964045000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.hi) - (1 : Rat))) = N3.frac (-141442931302834902757983073041) (429269841853217919459131392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (377725767947 : Int) * (13414682557913059983097856 : Int) = (5275114028868350055434375 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082P04AtanValue.hi) = N3.frac (5275114028868350055434375) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (429269841853217919459131392000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (429269841853217919459131392000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-141442931302834902757983073041 : Int) * 13414682557913059983097856 + (5275114028868350055434375 : Int) * 429269841853217919459131392000) * (429269841853217919459131392000 : Int) = (27360717620952299015916926959 : Int) * 429269841853217919459131392000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P04AtanValue.hi)) = N3.frac (27360717620952299015916926959) (429269841853217919459131392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt79 : (70080458085 : Int) * 8585396837064358389182627840000 ≤ (547214352255692919690310770299 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (547214352255692919690310770299 : Int) * 1099511627776 < ((70080458085 : Int)+1) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P04AtanValue.lo))) = N3.frac (70080458085) 1099511627776 := root129_rdn_cert (70080458085 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (429269841853217919459131392000 : Nat) := by decide +kernel
  have hInt83 : ((70080458107 : Int)-1) * 429269841853217919459131392000 < (27360717620952299015916926959 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (27360717620952299015916926959 : Int) * 1099511627776 ≤ (70080458107 : Int) * 429269841853217919459131392000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P04AtanValue.hi))) = N3.frac (70080458107) 1099511627776 := root129_rup_cert (70080458107 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082P04.g.lo = N3.frac (70080458085) (1099511627776) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (70080458085 : Int) * 1099511627776 = (70080458085 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P04AtanValue.lo))) = q11EdgeS005G007082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082P04.g.hi = N3.frac (70080458107) (1099511627776) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (70080458107 : Int) * 1099511627776 = (70080458107 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P04AtanValue.hi))) = q11EdgeS005G007082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082P04.l.lo = N3.frac (429495058441) (2199023255552) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (429495058441 : Int) * 2199023255552 = (429495058441 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.lo) = q11EdgeS005G007082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082P04.l.hi = N3.frac (107373764633) (549755813888) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (107373764633 : Int) * 549755813888 = (107373764633 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P04LogValue.hi) = q11EdgeS005G007082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082P04.a.lo = N3.frac (377725767945) (1099511627776) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (377725767945 : Int) * 1099511627776 = (377725767945 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082P04AtanValue.lo = q11EdgeS005G007082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082P04.a.hi = N3.frac (377725767947) (1099511627776) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (377725767947 : Int) * 1099511627776 = (377725767947 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082P04AtanValue.hi = q11EdgeS005G007082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082P04_exact : edge (q11EdgeS005G007082X - pinnedEdge 4) q11EdgeS005G007082Y = q11EdgeS005G007082P04 := by
  rw [q11EdgeS005G007082P04U_exact]
  exact q11EdgeS005G007082P04AtU_exact

end Li2Lean.P0.Q11Data
end
