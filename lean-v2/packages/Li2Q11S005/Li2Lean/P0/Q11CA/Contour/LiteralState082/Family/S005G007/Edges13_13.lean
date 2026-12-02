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

def q11EdgeS005G007082F04U : Rat := ((22095630298350002941 : Rat) / 3904186467964045000)
def q11EdgeS005G007082F04LogArgument : Rat := ((508188366794663136748219914894708649481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082F04AtanArgument : Rat := ((22095630298350002941 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082F04U_exact : q11EdgeS005G007082X + frequencyEdge 4 = q11EdgeS005G007082F04U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 2 + (9 : Int) * 3904186467964045000) * (3904186467964045000 : Int) = (22095630298350002941 : Int) * 3904186467964045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X + frequencyEdge 4) = N3.frac (22095630298350002941) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082F04U = N3.frac (22095630298350002941) (3904186467964045000) := by simp only [q11EdgeS005G007082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22095630298350002941 : Int) * 3904186467964045000 = (22095630298350002941 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X + frequencyEdge 4) = q11EdgeS005G007082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082F04LogArgument_exact : q11EdgeS005G007082F04U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082F04LogArgument := by
  have hBridge1 : q11EdgeS005G007082F04U = N3.frac (22095630298350002941) (3904186467964045000) := by simp only [q11EdgeS005G007082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (22095630298350002941 : Int) * (22095630298350002941 : Int) * (15242671976633564975087412762025000000 : Int) = (488216878281362639979219914894708649481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F04U * q11EdgeS005G007082F04U) = N3.frac (488216878281362639979219914894708649481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04U ^ 2) = (q11EdgeS005G007082F04U * q11EdgeS005G007082F04U) := pow_two q11EdgeS005G007082F04U
  have hBridge8 : (q11EdgeS005G007082F04U ^ 2) = N3.frac (488216878281362639979219914894708649481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((488216878281362639979219914894708649481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (508188366794663136748219914894708649481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082F04U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (508188366794663136748219914894708649481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082F04LogArgument = N3.frac (508188366794663136748219914894708649481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (508188366794663136748219914894708649481 : Int) * 15242671976633564975087412762025000000 = (508188366794663136748219914894708649481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082F04U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082F04AtanArgument_exact : q11EdgeS005G007082F04U / q11EdgeS005G007082Y = q11EdgeS005G007082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G007082F04U = N3.frac (22095630298350002941) (3904186467964045000) := by simp only [q11EdgeS005G007082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (22095630298350002941 : Int) * 780837293592809 * (4468947137000000000 : Int) = (22095630298350002941 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F04U / q11EdgeS005G007082Y) = N3.frac (22095630298350002941) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082F04AtanArgument = N3.frac (22095630298350002941) (4468947137000000000) := by simp only [q11EdgeS005G007082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22095630298350002941 : Int) * 4468947137000000000 = (22095630298350002941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082F04U / q11EdgeS005G007082Y) = q11EdgeS005G007082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082F04LogK : Int := 5
def q11EdgeS005G007082F04LogDown : Rat := ((1145548454463 : Rat) / 1099511627776)
def q11EdgeS005G007082F04LogUp : Rat := ((17899194601 : Rat) / 17179869184)
def q11EdgeS005G007082F04LogY : Rat := ((46036826687 : Rat) / 2245060082239)
theorem q11EdgeS005G007082F04LogK_exact : logRed q11EdgeS005G007082F04LogArgument = q11EdgeS005G007082F04LogK := by
  have hBridge1 : q11EdgeS005G007082F04LogArgument = N3.frac (508188366794663136748219914894708649481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-6989766491946617117464742473805411079 : Int) * 508188366794663136748219914894708649481 + (233037752387748996849105104443577828485 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082F04LogArgument.num = (508188366794663136748219914894708649481 : Int) ∧ q11EdgeS005G007082F04LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (-6989766491946617117464742473805411079) (233037752387748996849105104443577828485) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 508188366794663136748219914894708649481 := by decide +kernel
  have hInt6 : (508188366794663136748219914894708649481 : Nat) < 2 ^ (128 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 508188366794663136748219914894708649481 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 15242671976633564975087412762025000000 := by decide +kernel
  have hInt9 : (15242671976633564975087412762025000000 : Nat) < 2 ^ (123 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 15242671976633564975087412762025000000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (487765503252274079202797208384800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (508188366794663136748219914894708649481 : Int) * 1 * (487765503252274079202797208384800000000 : Int) = (508188366794663136748219914894708649481 : Int) * 15242671976633564975087412762025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F04LogArgument / pow2z (5 : Int)) = N3.frac (508188366794663136748219914894708649481) (487765503252274079202797208384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (487765503252274079202797208384800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (508188366794663136748219914894708649481 : Int) * 3 ≤ (4 : Int) * 487765503252274079202797208384800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (487765503252274079202797208384800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 487765503252274079202797208384800000000 ≤ (508188366794663136748219914894708649481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 123 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 508188366794663136748219914894708649481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G007082F04LogDown_exact : rdn (q11EdgeS005G007082F04LogArgument / pow2z q11EdgeS005G007082F04LogK) = q11EdgeS005G007082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G007082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F04LogArgument = N3.frac (508188366794663136748219914894708649481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (487765503252274079202797208384800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (508188366794663136748219914894708649481 : Int) * 1 * (487765503252274079202797208384800000000 : Int) = (508188366794663136748219914894708649481 : Int) * 15242671976633564975087412762025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F04LogArgument / pow2z q11EdgeS005G007082F04LogK) = N3.frac (508188366794663136748219914894708649481) (487765503252274079202797208384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (487765503252274079202797208384800000000 : Nat) := by decide +kernel
  have hInt17 : (1145548454463 : Int) * 487765503252274079202797208384800000000 ≤ (508188366794663136748219914894708649481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (508188366794663136748219914894708649481 : Int) * 1099511627776 < ((1145548454463 : Int)+1) * 487765503252274079202797208384800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082F04LogArgument / pow2z q11EdgeS005G007082F04LogK)) = N3.frac (1145548454463) 1099511627776 := root129_rdn_cert (1145548454463 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082F04LogDown = N3.frac (1145548454463) (1099511627776) := by simp only [q11EdgeS005G007082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1145548454463 : Int) * 1099511627776 = (1145548454463 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082F04LogArgument / pow2z q11EdgeS005G007082F04LogK)) = q11EdgeS005G007082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082F04LogUp_exact : rup (q11EdgeS005G007082F04LogArgument / pow2z q11EdgeS005G007082F04LogK) = q11EdgeS005G007082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G007082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F04LogArgument = N3.frac (508188366794663136748219914894708649481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (487765503252274079202797208384800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (508188366794663136748219914894708649481 : Int) * 1 * (487765503252274079202797208384800000000 : Int) = (508188366794663136748219914894708649481 : Int) * 15242671976633564975087412762025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F04LogArgument / pow2z q11EdgeS005G007082F04LogK) = N3.frac (508188366794663136748219914894708649481) (487765503252274079202797208384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (487765503252274079202797208384800000000 : Nat) := by decide +kernel
  have hInt17 : ((1145548454464 : Int)-1) * 487765503252274079202797208384800000000 < (508188366794663136748219914894708649481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (508188366794663136748219914894708649481 : Int) * 1099511627776 ≤ (1145548454464 : Int) * 487765503252274079202797208384800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082F04LogArgument / pow2z q11EdgeS005G007082F04LogK)) = N3.frac (1145548454464) 1099511627776 := root129_rup_cert (1145548454464 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082F04LogUp = N3.frac (17899194601) (17179869184) := by simp only [q11EdgeS005G007082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1145548454464 : Int) * 17179869184 = (17899194601 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082F04LogArgument / pow2z q11EdgeS005G007082F04LogK)) = q11EdgeS005G007082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082F04LogY_exact : logCoordinate q11EdgeS005G007082F04LogDown = q11EdgeS005G007082F04LogY := by
  have hBridge1 : q11EdgeS005G007082F04LogDown = N3.frac (1145548454463) (1099511627776) := by simp only [q11EdgeS005G007082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1145548454463 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (46036826687 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082F04LogDown - (1 : Rat)) = N3.frac (46036826687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1145548454463 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2245060082239 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082F04LogDown + (1 : Rat)) = N3.frac (2245060082239) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (46036826687 : Int) * 1099511627776 * (2245060082239 : Int) = (46036826687 : Int) * 1099511627776 * (2245060082239 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082F04LogDown - (1 : Rat)) / (q11EdgeS005G007082F04LogDown + (1 : Rat))) = N3.frac (46036826687) (2245060082239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082F04LogDown = ((q11EdgeS005G007082F04LogDown - (1 : Rat)) / (q11EdgeS005G007082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082F04LogDown = N3.frac (46036826687) (2245060082239) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46036826687 : Int) * 2245060082239 = (46036826687 : Int) * 2245060082239 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082F04LogDown = q11EdgeS005G007082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082F04LogH0 : Rat := ((11273111507023055807759697265744214678174393625247763521724512508269641392407544193209477256807739647319286284012759762932570988 : Rat) / 11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465)
def q11EdgeS005G007082F04LogH1 : Rat := ((745616169465469500205473720612501607740163443101285357109646144978459524626523221749412341157053994467 : Rat) / 2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665)
def q11EdgeS005G007082F04LogH2 : Rat := ((88762904794006836303882997946923006931638537379802532055215455426446544631648 : Rat) / 443681220978374780039234830279335205054982108955577381696224972108786556793865)
def q11EdgeS005G007082F04LogH3 : Rat := ((2515875392069409400321541627398808854197824954440175 : Rat) / 17605367978363504276294068015850891539909598434764213)
def q11EdgeS005G007082F04LogH4 : Rat := ((55462317006195519754348052 : Rat) / 498989182513435558882058979)
def q11EdgeS005G007082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082F04LogP1 : Rat := ((2119389411408875395969 : Rat) / 5040294772862985443253121)
def q11EdgeS005G007082F04LogP2 : Rat := ((4491811477192059290437440457946806541448961 : Rat) / 25404571397349934020626360773233609725699276240641)
def q11EdgeS005G007082F04LogP3 : Rat := ((9519897682805709669792286919155586227678321757725954339878638209 : Rat) / 128046528420887382406705578724194864373732210376790009147539674490270290561)
def q11EdgeS005G007082F04LogP4 : Rat := ((20176370346634309779139629570062536064490669657535591864055868510960897104109367979521 : Rat) / 645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881)
def q11EdgeS005G007082F04LogP5 : Rat := ((42761585673320777049899572798639746519486439041940895228828597982665480813267294301817455501839978357950849 : Rat) / 3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601)
def q11EdgeS005G007082F04LogP6 : Rat := ((90628451891089520360290323398293169476851431926323325573639117033418817455055834921484990351856210662981055788241482804314727681 : Rat) / 16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721)
theorem q11EdgeS005G007082F04LogH6_exact : hsum (q11EdgeS005G007082F04LogY ^ 2) 6 0 = q11EdgeS005G007082F04LogH6 := by
  have hBridge1 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge8 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082F04LogH5_exact : hsum (q11EdgeS005G007082F04LogY ^ 2) 5 1 = q11EdgeS005G007082F04LogH5 := by
  have hBridge1 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge8 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2119389411408875395969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5040294772862985443253121 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH6)) = q11EdgeS005G007082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 5 0 q11EdgeS005G007082F04LogH6 q11EdgeS005G007082F04LogH5 q11EdgeS005G007082F04LogH6_exact hBridge32
theorem q11EdgeS005G007082F04LogH4_exact : hsum (q11EdgeS005G007082F04LogY ^ 2) 4 2 = q11EdgeS005G007082F04LogH4 := by
  have hBridge1 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge8 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F04LogH4 = N3.frac (55462317006195519754348052) (498989182513435558882058979) := by simp only [q11EdgeS005G007082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55443242501492839875784331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2119389411408875395969 : Int) * (1 : Int) * (55443242501492839875784331 : Int) = (2119389411408875395969 : Int) * 5040294772862985443253121 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH5) = N3.frac (2119389411408875395969) (55443242501492839875784331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55443242501492839875784331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (498989182513435558882058979 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55443242501492839875784331 + (2119389411408875395969 : Int) * 9) * (498989182513435558882058979 : Int) = (55462317006195519754348052 : Int) * 9 * 55443242501492839875784331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH5)) = N3.frac (55462317006195519754348052) (498989182513435558882058979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (498989182513435558882058979 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (498989182513435558882058979 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55462317006195519754348052 : Int) * 498989182513435558882058979 = (55462317006195519754348052 : Int) * 498989182513435558882058979 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH5)) = q11EdgeS005G007082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 4 1 q11EdgeS005G007082F04LogH5 q11EdgeS005G007082F04LogH4 q11EdgeS005G007082F04LogH5_exact hBridge32
theorem q11EdgeS005G007082F04LogH3_exact : hsum (q11EdgeS005G007082F04LogY ^ 2) 3 3 = q11EdgeS005G007082F04LogH3 := by
  have hBridge1 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge8 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F04LogH3 = N3.frac (2515875392069409400321541627398808854197824954440175) (17605367978363504276294068015850891539909598434764213) := by simp only [q11EdgeS005G007082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F04LogH4 = N3.frac (55462317006195519754348052) (498989182513435558882058979) := by simp only [q11EdgeS005G007082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (498989182513435558882058979 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2515052568337643468042009716550127362844228347823459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2119389411408875395969 : Int) * (55462317006195519754348052 : Int) * (2515052568337643468042009716550127362844228347823459 : Int) = (117546247395133182790272978383070193370943802388 : Int) * 5040294772862985443253121 * 498989182513435558882058979 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH4) = N3.frac (117546247395133182790272978383070193370943802388) (2515052568337643468042009716550127362844228347823459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2515052568337643468042009716550127362844228347823459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17605367978363504276294068015850891539909598434764213 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2515052568337643468042009716550127362844228347823459 + (117546247395133182790272978383070193370943802388 : Int) * 7) * (17605367978363504276294068015850891539909598434764213 : Int) = (2515875392069409400321541627398808854197824954440175 : Int) * 7 * 2515052568337643468042009716550127362844228347823459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH4)) = N3.frac (2515875392069409400321541627398808854197824954440175) (17605367978363504276294068015850891539909598434764213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17605367978363504276294068015850891539909598434764213 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17605367978363504276294068015850891539909598434764213 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2515875392069409400321541627398808854197824954440175 : Int) * 17605367978363504276294068015850891539909598434764213 = (2515875392069409400321541627398808854197824954440175 : Int) * 17605367978363504276294068015850891539909598434764213 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH4)) = q11EdgeS005G007082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 3 2 q11EdgeS005G007082F04LogH4 q11EdgeS005G007082F04LogH3 q11EdgeS005G007082F04LogH4_exact hBridge32
theorem q11EdgeS005G007082F04LogH2_exact : hsum (q11EdgeS005G007082F04LogY ^ 2) 2 4 = q11EdgeS005G007082F04LogH2 := by
  have hBridge1 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge8 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F04LogH2 = N3.frac (88762904794006836303882997946923006931638537379802532055215455426446544631648) (443681220978374780039234830279335205054982108955577381696224972108786556793865) := by simp only [q11EdgeS005G007082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F04LogH3 = N3.frac (2515875392069409400321541627398808854197824954440175) (17605367978363504276294068015850891539909598434764213) := by simp only [q11EdgeS005G007082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17605367978363504276294068015850891539909598434764213 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (88736244195674956007846966055867041010996421791115476339244994421757311358773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2119389411408875395969 : Int) * (2515875392069409400321541627398808854197824954440175 : Int) * (88736244195674956007846966055867041010996421791115476339244994421757311358773 : Int) = (5332119666376059207206378211193184128423117737411143194092200937846654575 : Int) * 5040294772862985443253121 * 17605367978363504276294068015850891539909598434764213 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH3) = N3.frac (5332119666376059207206378211193184128423117737411143194092200937846654575) (88736244195674956007846966055867041010996421791115476339244994421757311358773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (88736244195674956007846966055867041010996421791115476339244994421757311358773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (443681220978374780039234830279335205054982108955577381696224972108786556793865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 88736244195674956007846966055867041010996421791115476339244994421757311358773 + (5332119666376059207206378211193184128423117737411143194092200937846654575 : Int) * 5) * (443681220978374780039234830279335205054982108955577381696224972108786556793865 : Int) = (88762904794006836303882997946923006931638537379802532055215455426446544631648 : Int) * 5 * 88736244195674956007846966055867041010996421791115476339244994421757311358773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH3)) = N3.frac (88762904794006836303882997946923006931638537379802532055215455426446544631648) (443681220978374780039234830279335205054982108955577381696224972108786556793865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443681220978374780039234830279335205054982108955577381696224972108786556793865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (443681220978374780039234830279335205054982108955577381696224972108786556793865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (88762904794006836303882997946923006931638537379802532055215455426446544631648 : Int) * 443681220978374780039234830279335205054982108955577381696224972108786556793865 = (88762904794006836303882997946923006931638537379802532055215455426446544631648 : Int) * 443681220978374780039234830279335205054982108955577381696224972108786556793865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH3)) = q11EdgeS005G007082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 2 3 q11EdgeS005G007082F04LogH3 q11EdgeS005G007082F04LogH2 q11EdgeS005G007082F04LogH3_exact hBridge32
theorem q11EdgeS005G007082F04LogH1_exact : hsum (q11EdgeS005G007082F04LogY ^ 2) 1 5 = q11EdgeS005G007082F04LogH1 := by
  have hBridge1 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge8 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F04LogH1 = N3.frac (745616169465469500205473720612501607740163443101285357109646144978459524626523221749412341157053994467) (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665) := by simp only [q11EdgeS005G007082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F04LogH2 = N3.frac (88762904794006836303882997946923006931638537379802532055215455426446544631648) (443681220978374780039234830279335205054982108955577381696224972108786556793865) := by simp only [q11EdgeS005G007082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (443681220978374780039234830279335205054982108955577381696224972108786556793865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2119389411408875395969 : Int) * (88762904794006836303882997946923006931638537379802532055215455426446544631648 : Int) * (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 : Int) = (188123160546312192969068197603486486120989275506611010393958471591458330758950667370204907249026912 : Int) * 5040294772862985443253121 * 443681220978374780039234830279335205054982108955577381696224972108786556793865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH2) = N3.frac (188123160546312192969068197603486486120989275506611010393958471591458330758950667370204907249026912) (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 + (188123160546312192969068197603486486120989275506611010393958471591458330758950667370204907249026912 : Int) * 3) * (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 : Int) = (745616169465469500205473720612501607740163443101285357109646144978459524626523221749412341157053994467 : Int) * 3 * 2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH2)) = N3.frac (745616169465469500205473720612501607740163443101285357109646144978459524626523221749412341157053994467) (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (745616169465469500205473720612501607740163443101285357109646144978459524626523221749412341157053994467 : Int) * 2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 = (745616169465469500205473720612501607740163443101285357109646144978459524626523221749412341157053994467 : Int) * 2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH2)) = q11EdgeS005G007082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 1 4 q11EdgeS005G007082F04LogH2 q11EdgeS005G007082F04LogH1 q11EdgeS005G007082F04LogH2_exact hBridge32
theorem q11EdgeS005G007082F04LogH0_exact : hsum (q11EdgeS005G007082F04LogY ^ 2) 0 6 = q11EdgeS005G007082F04LogH0 := by
  have hBridge1 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge8 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F04LogH0 = N3.frac (11273111507023055807759697265744214678174393625247763521724512508269641392407544193209477256807739647319286284012759762932570988) (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465) := by simp only [q11EdgeS005G007082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F04LogH1 = N3.frac (745616169465469500205473720612501607740163443101285357109646144978459524626523221749412341157053994467) (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665) := by simp only [q11EdgeS005G007082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2119389411408875395969 : Int) * (745616169465469500205473720612501607740163443101285357109646144978459524626523221749412341157053994467 : Int) * (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 : Int) = (1580251014540361695410026176673913936041638312794573629410354057385386076463089065028618600453544287712258156542207760103523 : Int) * 5040294772862985443253121 * 2236284138914769564037513957244694363762127361477336238297756559520604198887292813246126408749414902665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH1) = N3.frac (1580251014540361695410026176673913936041638312794573629410354057385386076463089065028618600453544287712258156542207760103523) (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 + (1580251014540361695410026176673913936041638312794573629410354057385386076463089065028618600453544287712258156542207760103523 : Int) * 1) * (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 : Int) = (11273111507023055807759697265744214678174393625247763521724512508269641392407544193209477256807739647319286284012759762932570988 : Int) * 1 * 11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH1)) = N3.frac (11273111507023055807759697265744214678174393625247763521724512508269641392407544193209477256807739647319286284012759762932570988) (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11273111507023055807759697265744214678174393625247763521724512508269641392407544193209477256807739647319286284012759762932570988 : Int) * 11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 = (11273111507023055807759697265744214678174393625247763521724512508269641392407544193209477256807739647319286284012759762932570988 : Int) * 11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082F04LogY ^ 2) * q11EdgeS005G007082F04LogH1)) = q11EdgeS005G007082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 0 5 q11EdgeS005G007082F04LogH1 q11EdgeS005G007082F04LogH0 q11EdgeS005G007082F04LogH1_exact hBridge32
theorem q11EdgeS005G007082F04LogP0_exact : (q11EdgeS005G007082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082F04LogP0 := by
  have hBridge1 : q11EdgeS005G007082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082F04LogP1_exact : (q11EdgeS005G007082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082F04LogP1 := by
  have hBridge1 : q11EdgeS005G007082F04LogP1 = N3.frac (2119389411408875395969) (5040294772862985443253121) := by simp only [q11EdgeS005G007082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge10 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2119389411408875395969 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 1 * 5040294772862985443253121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F04LogP0 * (q11EdgeS005G007082F04LogY ^ 2)) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2119389411408875395969 : Int) * 5040294772862985443253121 = (2119389411408875395969 : Int) * 5040294772862985443253121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F04LogP0 * (q11EdgeS005G007082F04LogY ^ 2)) = q11EdgeS005G007082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 0 q11EdgeS005G007082F04LogP0 q11EdgeS005G007082F04LogP1 q11EdgeS005G007082F04LogP0_exact hBridge19
theorem q11EdgeS005G007082F04LogP2_exact : (q11EdgeS005G007082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082F04LogP2 := by
  have hBridge1 : q11EdgeS005G007082F04LogP2 = N3.frac (4491811477192059290437440457946806541448961) (25404571397349934020626360773233609725699276240641) := by simp only [q11EdgeS005G007082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F04LogP1 = N3.frac (2119389411408875395969) (5040294772862985443253121) := by simp only [q11EdgeS005G007082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge10 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge9.trans hBridge8
  have hInt11 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25404571397349934020626360773233609725699276240641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2119389411408875395969 : Int) * (2119389411408875395969 : Int) * (25404571397349934020626360773233609725699276240641 : Int) = (4491811477192059290437440457946806541448961 : Int) * 5040294772862985443253121 * 5040294772862985443253121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F04LogP1 * (q11EdgeS005G007082F04LogY ^ 2)) = N3.frac (4491811477192059290437440457946806541448961) (25404571397349934020626360773233609725699276240641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25404571397349934020626360773233609725699276240641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25404571397349934020626360773233609725699276240641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4491811477192059290437440457946806541448961 : Int) * 25404571397349934020626360773233609725699276240641 = (4491811477192059290437440457946806541448961 : Int) * 25404571397349934020626360773233609725699276240641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F04LogP1 * (q11EdgeS005G007082F04LogY ^ 2)) = q11EdgeS005G007082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 1 q11EdgeS005G007082F04LogP1 q11EdgeS005G007082F04LogP2 q11EdgeS005G007082F04LogP1_exact hBridge19
theorem q11EdgeS005G007082F04LogP3_exact : (q11EdgeS005G007082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082F04LogP3 := by
  have hBridge1 : q11EdgeS005G007082F04LogP3 = N3.frac (9519897682805709669792286919155586227678321757725954339878638209) (128046528420887382406705578724194864373732210376790009147539674490270290561) := by simp only [q11EdgeS005G007082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F04LogP2 = N3.frac (4491811477192059290437440457946806541448961) (25404571397349934020626360773233609725699276240641) := by simp only [q11EdgeS005G007082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge10 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge9.trans hBridge8
  have hInt11 : (25404571397349934020626360773233609725699276240641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (128046528420887382406705578724194864373732210376790009147539674490270290561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4491811477192059290437440457946806541448961 : Int) * (2119389411408875395969 : Int) * (128046528420887382406705578724194864373732210376790009147539674490270290561 : Int) = (9519897682805709669792286919155586227678321757725954339878638209 : Int) * 25404571397349934020626360773233609725699276240641 * 5040294772862985443253121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F04LogP2 * (q11EdgeS005G007082F04LogY ^ 2)) = N3.frac (9519897682805709669792286919155586227678321757725954339878638209) (128046528420887382406705578724194864373732210376790009147539674490270290561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128046528420887382406705578724194864373732210376790009147539674490270290561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (128046528420887382406705578724194864373732210376790009147539674490270290561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9519897682805709669792286919155586227678321757725954339878638209 : Int) * 128046528420887382406705578724194864373732210376790009147539674490270290561 = (9519897682805709669792286919155586227678321757725954339878638209 : Int) * 128046528420887382406705578724194864373732210376790009147539674490270290561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F04LogP2 * (q11EdgeS005G007082F04LogY ^ 2)) = q11EdgeS005G007082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 2 q11EdgeS005G007082F04LogP2 q11EdgeS005G007082F04LogP3 q11EdgeS005G007082F04LogP2_exact hBridge19
theorem q11EdgeS005G007082F04LogP4_exact : (q11EdgeS005G007082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082F04LogP4 := by
  have hBridge1 : q11EdgeS005G007082F04LogP4 = N3.frac (20176370346634309779139629570062536064490669657535591864055868510960897104109367979521) (645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881) := by simp only [q11EdgeS005G007082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F04LogP3 = N3.frac (9519897682805709669792286919155586227678321757725954339878638209) (128046528420887382406705578724194864373732210376790009147539674490270290561) := by simp only [q11EdgeS005G007082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge10 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge9.trans hBridge8
  have hInt11 : (128046528420887382406705578724194864373732210376790009147539674490270290561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9519897682805709669792286919155586227678321757725954339878638209 : Int) * (2119389411408875395969 : Int) * (645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881 : Int) = (20176370346634309779139629570062536064490669657535591864055868510960897104109367979521 : Int) * 128046528420887382406705578724194864373732210376790009147539674490270290561 * 5040294772862985443253121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F04LogP3 * (q11EdgeS005G007082F04LogY ^ 2)) = N3.frac (20176370346634309779139629570062536064490669657535591864055868510960897104109367979521) (645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20176370346634309779139629570062536064490669657535591864055868510960897104109367979521 : Int) * 645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881 = (20176370346634309779139629570062536064490669657535591864055868510960897104109367979521 : Int) * 645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F04LogP3 * (q11EdgeS005G007082F04LogY ^ 2)) = q11EdgeS005G007082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 3 q11EdgeS005G007082F04LogP3 q11EdgeS005G007082F04LogP4 q11EdgeS005G007082F04LogP3_exact hBridge19
theorem q11EdgeS005G007082F04LogP5_exact : (q11EdgeS005G007082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082F04LogP5 := by
  have hBridge1 : q11EdgeS005G007082F04LogP5 = N3.frac (42761585673320777049899572798639746519486439041940895228828597982665480813267294301817455501839978357950849) (3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601) := by simp only [q11EdgeS005G007082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F04LogP4 = N3.frac (20176370346634309779139629570062536064490669657535591864055868510960897104109367979521) (645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881) := by simp only [q11EdgeS005G007082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge10 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge9.trans hBridge8
  have hInt11 : (645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20176370346634309779139629570062536064490669657535591864055868510960897104109367979521 : Int) * (2119389411408875395969 : Int) * (3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601 : Int) = (42761585673320777049899572798639746519486439041940895228828597982665480813267294301817455501839978357950849 : Int) * 645392247883050379231605759666578459960209916732275970648703191780838152637025342928175009740090881 * 5040294772862985443253121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F04LogP4 * (q11EdgeS005G007082F04LogY ^ 2)) = N3.frac (42761585673320777049899572798639746519486439041940895228828597982665480813267294301817455501839978357950849) (3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42761585673320777049899572798639746519486439041940895228828597982665480813267294301817455501839978357950849 : Int) * 3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601 = (42761585673320777049899572798639746519486439041940895228828597982665480813267294301817455501839978357950849 : Int) * 3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F04LogP4 * (q11EdgeS005G007082F04LogY ^ 2)) = q11EdgeS005G007082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 4 q11EdgeS005G007082F04LogP4 q11EdgeS005G007082F04LogP5 q11EdgeS005G007082F04LogP4_exact hBridge19
theorem q11EdgeS005G007082F04LogP6_exact : (q11EdgeS005G007082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082F04LogP6 := by
  have hBridge1 : q11EdgeS005G007082F04LogP6 = N3.frac (90628451891089520360290323398293169476851431926323325573639117033418817455055834921484990351856210662981055788241482804314727681) (16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721) := by simp only [q11EdgeS005G007082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F04LogP5 = N3.frac (42761585673320777049899572798639746519486439041940895228828597982665480813267294301817455501839978357950849) (3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601) := by simp only [q11EdgeS005G007082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge10 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge9.trans hBridge8
  have hInt11 : (3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42761585673320777049899572798639746519486439041940895228828597982665480813267294301817455501839978357950849 : Int) * (2119389411408875395969 : Int) * (16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721 : Int) = (90628451891089520360290323398293169476851431926323325573639117033418817455055834921484990351856210662981055788241482804314727681 : Int) * 3252967173451231008965162262501454766013954397383829422249668731374388457815607822263910140896763666098578362440466826889601 * 5040294772862985443253121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F04LogP5 * (q11EdgeS005G007082F04LogY ^ 2)) = N3.frac (90628451891089520360290323398293169476851431926323325573639117033418817455055834921484990351856210662981055788241482804314727681) (16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (90628451891089520360290323398293169476851431926323325573639117033418817455055834921484990351856210662981055788241482804314727681 : Int) * 16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721 = (90628451891089520360290323398293169476851431926323325573639117033418817455055834921484990351856210662981055788241482804314727681 : Int) * 16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F04LogP5 * (q11EdgeS005G007082F04LogY ^ 2)) = q11EdgeS005G007082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04LogY ^ 2) 5 q11EdgeS005G007082F04LogP5 q11EdgeS005G007082F04LogP6 q11EdgeS005G007082F04LogP5_exact hBridge19
def q11EdgeS005G007082F04LogPositive : QI := ⟨((3855716049085 : Rat) / 1099511627776), ((3855716049087 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082F04LogPositive_exact : logPos q11EdgeS005G007082F04LogArgument q11EdgeS005G007082F04LogK = q11EdgeS005G007082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082F04LogArgument q11EdgeS005G007082F04LogK q11EdgeS005G007082F04LogDown q11EdgeS005G007082F04LogUp q11EdgeS005G007082F04LogY q11EdgeS005G007082F04LogH0 q11EdgeS005G007082F04LogP6 q11EdgeS005G007082F04LogPositive
    q11EdgeS005G007082F04LogDown_exact q11EdgeS005G007082F04LogUp_exact q11EdgeS005G007082F04LogY_exact q11EdgeS005G007082F04LogH0_exact q11EdgeS005G007082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F04LogDown = N3.frac (1145548454463) (1099511627776) := by simp only [q11EdgeS005G007082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082F04LogUp = N3.frac (17899194601) (17179869184) := by simp only [q11EdgeS005G007082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082F04LogY = N3.frac (46036826687) (2245060082239) := by simp only [q11EdgeS005G007082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082F04LogH0 = N3.frac (11273111507023055807759697265744214678174393625247763521724512508269641392407544193209477256807739647319286284012759762932570988) (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465) := by simp only [q11EdgeS005G007082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082F04LogP6 = N3.frac (90628451891089520360290323398293169476851431926323325573639117033418817455055834921484990351856210662981055788241482804314727681) (16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721) := by simp only [q11EdgeS005G007082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1145548454463 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2245060082239 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2245060082239 ≤ (46036826687 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G007082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46036826687 : Int) * (11273111507023055807759697265744214678174393625247763521724512508269641392407544193209477256807739647319286284012759762932570988 : Int) * (25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135 : Int) = (518978280672045803534961972766654193212036040886848916683992141702773135045907469694077946757526101023856486809631680102693977441880356756 : Int) * 2245060082239 * 11271531256008515446064287239567540764238351986934968948095102154212256006331081104144448638207286103031574025856217555172467465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogH0) = N3.frac (518978280672045803534961972766654193212036040886848916683992141702773135045907469694077946757526101023856486809631680102693977441880356756) (25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (518978280672045803534961972766654193212036040886848916683992141702773135045907469694077946757526101023856486809631680102693977441880356756 : Int) * (25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135 : Int) = (1037956561344091607069923945533308386424072081773697833367984283405546270091814939388155893515052202047712973619263360205387954883760713512 : Int) * 1 * 25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogH0)) = N3.frac (1037956561344091607069923945533308386424072081773697833367984283405546270091814939388155893515052202047712973619263360205387954883760713512) (25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (36809810777429278692667776786404490951063050689955289449298594619935845673991355427592290873946485026569102350619949701571092860355404594346187573823715628160319 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46036826687 : Int) * (90628451891089520360290323398293169476851431926323325573639117033418817455055834921484990351856210662981055788241482804314727681 : Int) * (36809810777429278692667776786404490951063050689955289449298594619935845673991355427592290873946485026569102350619949701571092860355404594346187573823715628160319 : Int) = (4172246332621205648428643415290403514821727830039925492559098886751211686262895884188486753500271519036220232087551316366127854051798422847 : Int) * 2245060082239 * 16395913440641120169520055216896060670426588694619770425941086011494959232562783667635397197081171521389467365269321554518524020875392034767365694721 := by decide +kernel
  have hBridge31 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) = N3.frac (4172246332621205648428643415290403514821727830039925492559098886751211686262895884188486753500271519036220232087551316366127854051798422847) (36809810777429278692667776786404490951063050689955289449298594619935845673991355427592290873946485026569102350619949701571092860355404594346187573823715628160319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2245060082239 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (46036826687 : Int) * (46036826687 : Int) * (5040294772862985443253121 : Int) = (2119389411408875395969 : Int) * 2245060082239 * 2245060082239 := by decide +kernel
  have hBridge36 : (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) = N3.frac (2119389411408875395969) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G007082F04LogY ^ 2) = (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogY) := pow_two q11EdgeS005G007082F04LogY
  have hBridge38 : (q11EdgeS005G007082F04LogY ^ 2) = N3.frac (2119389411408875395969) (5040294772862985443253121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5040294772862985443253121 - (2119389411408875395969 : Int) * 1) * (5040294772862985443253121 : Int) = (5038175383451576567857152 : Int) * 1 * 5040294772862985443253121 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2)) = N3.frac (5038175383451576567857152) (5040294772862985443253121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (36809810777429278692667776786404490951063050689955289449298594619935845673991355427592290873946485026569102350619949701571092860355404594346187573823715628160319 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5040294772862985443253121 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (36794332650313047698027520334930895264748664817368727576775638787824436401544472501665800321582461932182364582094031887310054852904102846432307269532348084912128 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5038175383451576567857152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4172246332621205648428643415290403514821727830039925492559098886751211686262895884188486753500271519036220232087551316366127854051798422847 : Int) * 5040294772862985443253121 * (36794332650313047698027520334930895264748664817368727576775638787824436401544472501665800321582461932182364582094031887310054852904102846432307269532348084912128 : Int) = (4172246332621205648428643415290403514821727830039925492559098886751211686262895884188486753500271519036220232087551316366127854051798422847 : Int) * 36809810777429278692667776786404490951063050689955289449298594619935845673991355427592290873946485026569102350619949701571092860355404594346187573823715628160319 * (5038175383451576567857152 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) / ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2))) = N3.frac (4172246332621205648428643415290403514821727830039925492559098886751211686262895884188486753500271519036220232087551316366127854051798422847) (36794332650313047698027520334930895264748664817368727576775638787824436401544472501665800321582461932182364582094031887310054852904102846432307269532348084912128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (36794332650313047698027520334930895264748664817368727576775638787824436401544472501665800321582461932182364582094031887310054852904102846432307269532348084912128 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (18397166325156523849013760167465447632374332408684363788387819393912218200772236250832900160791230966091182291047015943655027426452051423216153634766174042456064 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (4172246332621205648428643415290403514821727830039925492559098886751211686262895884188486753500271519036220232087551316366127854051798422847 : Int) * (18397166325156523849013760167465447632374332408684363788387819393912218200772236250832900160791230966091182291047015943655027426452051423216153634766174042456064 : Int) = (4172246332621205648428643415290403514821727830039925492559098886751211686262895884188486753500271519036220232087551316366127854051798422847 : Int) * 1 * 36794332650313047698027520334930895264748664817368727576775638787824436401544472501665800321582461932182364582094031887310054852904102846432307269532348084912128 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) / ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2)))) = N3.frac (4172246332621205648428643415290403514821727830039925492559098886751211686262895884188486753500271519036220232087551316366127854051798422847) (18397166325156523849013760167465447632374332408684363788387819393912218200772236250832900160791230966091182291047015943655027426452051423216153634766174042456064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS005G007082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G007082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G007082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G007082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((17899194601 : Int) * 1099511627776 - (1145548454463 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G007082F04LogUp - q11EdgeS005G007082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1145548454463 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1145548454463 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1145548454463 : Int) = (1 : Int) * 1099511627776 * (1145548454463 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G007082F04LogUp - q11EdgeS005G007082F04LogDown) / q11EdgeS005G007082F04LogDown) = N3.frac (1) (1145548454463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (18397166325156523849013760167465447632374332408684363788387819393912218200772236250832900160791230966091182291047015943655027426452051423216153634766174042456064 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1011844147883608811695756809210599619780588282477640008361330066665172001042472993795809508843517703135015026007585876901026508454862828276888449912139572335083520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1037956561344091607069923945533308386424072081773697833367984283405546270091814939388155893515052202047712973619263360205387954883760713512 : Int) * 18397166325156523849013760167465447632374332408684363788387819393912218200772236250832900160791230966091182291047015943655027426452051423216153634766174042456064 - (4172246332621205648428643415290403514821727830039925492559098886751211686262895884188486753500271519036220232087551316366127854051798422847 : Int) * 25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135) * (1011844147883608811695756809210599619780588282477640008361330066665172001042472993795809508843517703135015026007585876901026508454862828276888449912139572335083520 : Int) = (41503231717903560228287795643701921883681164263470659773693458687672087108395894762136552135857613917619721576200435033902192032427329031369721051025125185253239 : Int) * 25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135 * 18397166325156523849013760167465447632374332408684363788387819393912218200772236250832900160791230966091182291047015943655027426452051423216153634766174042456064 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) / ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2))))) = N3.frac (41503231717903560228287795643701921883681164263470659773693458687672087108395894762136552135857613917619721576200435033902192032427329031369721051025125185253239) (1011844147883608811695756809210599619780588282477640008361330066665172001042472993795809508843517703135015026007585876901026508454862828276888449912139572335083520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G007082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1011844147883608811695756809210599619780588282477640008361330066665172001042472993795809508843517703135015026007585876901026508454862828276888449912139572335083520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (19299395520851303323664795097553245921718373918106842200495339711478652973985156894603910614843706190777111549522130525608568352792030873811501501314917990400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((41503231717903560228287795643701921883681164263470659773693458687672087108395894762136552135857613917619721576200435033902192032427329031369721051025125185253239 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1011844147883608811695756809210599619780588282477640008361330066665172001042472993795809508843517703135015026007585876901026508454862828276888449912139572335083520) * (19299395520851303323664795097553245921718373918106842200495339711478652973985156894603910614843706190777111549522130525608568352792030873811501501314917990400000000000000000000 : Int) = (67678219281691027885836644283908250039685922547078874233989504085687048480579506710949206768903899835492237755458644471484763896728930842866970577160821667057638554394912224859 : Int) * 1011844147883608811695756809210599619780588282477640008361330066665172001042472993795809508843517703135015026007585876901026508454862828276888449912139572335083520 * 200000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) / ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2))))) + ((q11EdgeS005G007082F04LogK : Rat) * L2.lo)) = N3.frac (67678219281691027885836644283908250039685922547078874233989504085687048480579506710949206768903899835492237755458644471484763896728930842866970577160821667057638554394912224859) (19299395520851303323664795097553245921718373918106842200495339711478652973985156894603910614843706190777111549522130525608568352792030873811501501314917990400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (18397166325156523849013760167465447632374332408684363788387819393912218200772236250832900160791230966091182291047015943655027426452051423216153634766174042456064 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (112427127542623201299528534356733291086732031386404445373481118518352444560274777088423278760390855903890558445287319655669612050540314252987605545793285815009280 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1037956561344091607069923945533308386424072081773697833367984283405546270091814939388155893515052202047712973619263360205387954883760713512 : Int) * 18397166325156523849013760167465447632374332408684363788387819393912218200772236250832900160791230966091182291047015943655027426452051423216153634766174042456064 + (4172246332621205648428643415290403514821727830039925492559098886751211686262895884188486753500271519036220232087551316366127854051798422847 : Int) * 25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135) * (112427127542623201299528534356733291086732031386404445373481118518352444560274777088423278760390855903890558445287319655669612050540314252987605545793285815009280 : Int) = (4611470190878173358749638082254472722778701671016956017813760972108497656953043959964353935705170273875606124342829433444019584217439964018888346107869223529601 : Int) * 25305264888573936650225390478944421362955939421986050440155301364728873529835378648332314783428961296001067409702376096804975326801451854135 * 18397166325156523849013760167465447632374332408684363788387819393912218200772236250832900160791230966091182291047015943655027426452051423216153634766174042456064 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) / ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2))))) = N3.frac (4611470190878173358749638082254472722778701671016956017813760972108497656953043959964353935705170273875606124342829433444019584217439964018888346107869223529601) (112427127542623201299528534356733291086732031386404445373481118518352444560274777088423278760390855903890558445287319655669612050540314252987605545793285815009280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (112427127542623201299528534356733291086732031386404445373481118518352444560274777088423278760390855903890558445287319655669612050540314252987605545793285815009280 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1145548454463 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (144549163983372687385108115601514231397226897496805715480190009523596000148924713399401358406216814733573575143940839557289501207837546896698349987448510333583360 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((4611470190878173358749638082254472722778701671016956017813760972108497656953043959964353935705170273875606124342829433444019584217439964018888346107869223529601 : Int) * 1145548454463 + (1 : Int) * 112427127542623201299528534356733291086732031386404445373481118518352444560274777088423278760390855903890558445287319655669612050540314252987605545793285815009280) * (144549163983372687385108115601514231397226897496805715480190009523596000148924713399401358406216814733573575143940839557289501207837546896698349987448510333583360 : Int) = (5929033102683834830813882923667848710886854044083107231342568555442083820516811068741906924495949889972990214950653880129047236115815063826493551062498830100207 : Int) * 112427127542623201299528534356733291086732031386404445373481118518352444560274777088423278760390855903890558445287319655669612050540314252987605545793285815009280 * 1145548454463 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) / ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2))))) + ((q11EdgeS005G007082F04LogUp - q11EdgeS005G007082F04LogDown) / q11EdgeS005G007082F04LogDown)) = N3.frac (5929033102683834830813882923667848710886854044083107231342568555442083820516811068741906924495949889972990214950653880129047236115815063826493551062498830100207) (144549163983372687385108115601514231397226897496805715480190009523596000148924713399401358406216814733573575143940839557289501207837546896698349987448510333583360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G007082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (144549163983372687385108115601514231397226897496805715480190009523596000148924713399401358406216814733573575143940839557289501207837546896698349987448510333583360 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2757056502978757617666399299650463703102624845443834600070762815925521853426450984943415802120529455825301649931732932229795478970290124830214500187845427200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((5929033102683834830813882923667848710886854044083107231342568555442083820516811068741906924495949889972990214950653880129047236115815063826493551062498830100207 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 144549163983372687385108115601514231397226897496805715480190009523596000148924713399401358406216814733573575143940839557289501207837546896698349987448510333583360) * (2757056502978757617666399299650463703102624845443834600070762815925521853426450984943415802120529455825301649931732932229795478970290124830214500187845427200000000000000000000 : Int) = (9668317040243982169051635909471675117579026614945147297405777997753905778764003411700102746653788931645599616748433548816290182765533107142924426881343208816158219719534388723 : Int) * 144549163983372687385108115601514231397226897496805715480190009523596000148924713399401358406216814733573575143940839557289501207837546896698349987448510333583360 * 100000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) / ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2))))) + ((q11EdgeS005G007082F04LogUp - q11EdgeS005G007082F04LogDown) / q11EdgeS005G007082F04LogDown)) + ((q11EdgeS005G007082F04LogK : Rat) * L2.hi)) = N3.frac (9668317040243982169051635909471675117579026614945147297405777997753905778764003411700102746653788931645599616748433548816290182765533107142924426881343208816158219719534388723) (2757056502978757617666399299650463703102624845443834600070762815925521853426450984943415802120529455825301649931732932229795478970290124830214500187845427200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (19299395520851303323664795097553245921718373918106842200495339711478652973985156894603910614843706190777111549522130525608568352792030873811501501314917990400000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3855716049085 : Int) * 19299395520851303323664795097553245921718373918106842200495339711478652973985156894603910614843706190777111549522130525608568352792030873811501501314917990400000000000000000000 ≤ (67678219281691027885836644283908250039685922547078874233989504085687048480579506710949206768903899835492237755458644471484763896728930842866970577160821667057638554394912224859 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (67678219281691027885836644283908250039685922547078874233989504085687048480579506710949206768903899835492237755458644471484763896728930842866970577160821667057638554394912224859 : Int) * 1099511627776 < ((3855716049085 : Int)+1) * 19299395520851303323664795097553245921718373918106842200495339711478652973985156894603910614843706190777111549522130525608568352792030873811501501314917990400000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) / ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2))))) + ((q11EdgeS005G007082F04LogK : Rat) * L2.lo))) = N3.frac (3855716049085) 1099511627776 := root129_rdn_cert (3855716049085 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2757056502978757617666399299650463703102624845443834600070762815925521853426450984943415802120529455825301649931732932229795478970290124830214500187845427200000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3855716049087 : Int)-1) * 2757056502978757617666399299650463703102624845443834600070762815925521853426450984943415802120529455825301649931732932229795478970290124830214500187845427200000000000000000000 < (9668317040243982169051635909471675117579026614945147297405777997753905778764003411700102746653788931645599616748433548816290182765533107142924426881343208816158219719534388723 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (9668317040243982169051635909471675117579026614945147297405777997753905778764003411700102746653788931645599616748433548816290182765533107142924426881343208816158219719534388723 : Int) * 1099511627776 ≤ (3855716049087 : Int) * 2757056502978757617666399299650463703102624845443834600070762815925521853426450984943415802120529455825301649931732932229795478970290124830214500187845427200000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) / ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2))))) + ((q11EdgeS005G007082F04LogUp - q11EdgeS005G007082F04LogDown) / q11EdgeS005G007082F04LogDown)) + ((q11EdgeS005G007082F04LogK : Rat) * L2.hi))) = N3.frac (3855716049087) 1099511627776 := root129_rup_cert (3855716049087 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G007082F04LogPositive.lo = N3.frac (3855716049085) (1099511627776) := by simp only [q11EdgeS005G007082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G007082F04LogPositive.hi = N3.frac (3855716049087) (1099511627776) := by simp only [q11EdgeS005G007082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3855716049085 : Int) * 1099511627776 = (3855716049085 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) / ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2))))) + ((q11EdgeS005G007082F04LogK : Rat) * L2.lo))) = q11EdgeS005G007082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3855716049087 : Int) * 1099511627776 = (3855716049087 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F04LogY * q11EdgeS005G007082F04LogP6) / ((1 : Rat) - (q11EdgeS005G007082F04LogY ^ 2))))) + ((q11EdgeS005G007082F04LogUp - q11EdgeS005G007082F04LogDown) / q11EdgeS005G007082F04LogDown)) + ((q11EdgeS005G007082F04LogK : Rat) * L2.hi))) = q11EdgeS005G007082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G007082F04LogValue : QI := ⟨((3855716049085 : Rat) / 1099511627776), ((3855716049087 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082F04LogValue_exact : logI q11EdgeS005G007082F04LogArgument = q11EdgeS005G007082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082F04LogArgument q11EdgeS005G007082F04LogK q11EdgeS005G007082F04LogPositive q11EdgeS005G007082F04LogValue q11EdgeS005G007082F04LogK_exact q11EdgeS005G007082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F04LogArgument = N3.frac (508188366794663136748219914894708649481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (508188366794663136748219914894708649481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082F04LogPositive.lo = N3.frac (3855716049085) (1099511627776) := by simp only [q11EdgeS005G007082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082F04LogPositive.hi = N3.frac (3855716049087) (1099511627776) := by simp only [q11EdgeS005G007082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082F04LogValue.lo = N3.frac (3855716049085) (1099511627776) := by simp only [q11EdgeS005G007082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082F04LogValue.hi = N3.frac (3855716049087) (1099511627776) := by simp only [q11EdgeS005G007082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3855716049085 : Int) * 1099511627776 = (3855716049085 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082F04LogPositive.lo = q11EdgeS005G007082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3855716049087 : Int) * 1099511627776 = (3855716049087 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082F04LogPositive.hi = q11EdgeS005G007082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082F04AtanMagnitude : Rat := ((22095630298350002941 : Rat) / 4468947137000000000)
def q11EdgeS005G007082F04AtanReduced : Rat := ((4468947137000000000 : Rat) / 22095630298350002941)
def q11EdgeS005G007082F04AtanRatio : Rat := ((-4219841750350002941 : Rat) / 92851468330400011764)
def q11EdgeS005G007082F04AtanDown : Rat := ((-49969754441 : Rat) / 1099511627776)
def q11EdgeS005G007082F04AtanUp : Rat := ((-6246219305 : Rat) / 137438953472)
def q11EdgeS005G007082F04AtanIndex : Nat := 1
theorem q11EdgeS005G007082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082F04AtanArgument = q11EdgeS005G007082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082F04AtanArgument = N3.frac (22095630298350002941) (4468947137000000000) := by simp only [q11EdgeS005G007082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4468947137000000000 ≤ (22095630298350002941 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082F04AtanMagnitude = N3.frac (22095630298350002941) (4468947137000000000) := by simp only [q11EdgeS005G007082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22095630298350002941 : Int) * 4468947137000000000 = (22095630298350002941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082F04AtanArgument = q11EdgeS005G007082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082F04AtanMagnitude = q11EdgeS005G007082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G007082F04AtanMagnitude = N3.frac (22095630298350002941) (4468947137000000000) := by simp only [q11EdgeS005G007082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4468947137000000000 < (22095630298350002941 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22095630298350002941 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22095630298350002941 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4468947137000000000 * (22095630298350002941 : Int) = (4468947137000000000 : Int) * 1 * (22095630298350002941 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G007082F04AtanMagnitude) = N3.frac (4468947137000000000) (22095630298350002941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G007082F04AtanReduced = N3.frac (4468947137000000000) (22095630298350002941) := by simp only [q11EdgeS005G007082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (22095630298350002941 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (22095630298350002941 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4468947137000000000 : Int) * 22095630298350002941 = (4468947137000000000 : Int) * 22095630298350002941 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G007082F04AtanMagnitude) = q11EdgeS005G007082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G007082F04AtanIndex_exact : atIdx q11EdgeS005G007082F04AtanReduced = q11EdgeS005G007082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G007082F04AtanReduced = N3.frac (4468947137000000000) (22095630298350002941) := by simp only [q11EdgeS005G007082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (22095630298350002941 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 22095630298350002941 ≤ (4468947137000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (22095630298350002941 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (4468947137000000000 : Int) * 8 < (3 : Int) * 22095630298350002941 := by decide +kernel
  have hBridge25 : q11EdgeS005G007082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G007082F04AtanIndex]
theorem q11EdgeS005G007082F04AtanRatio_exact : (q11EdgeS005G007082F04AtanReduced - (q11EdgeS005G007082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082F04AtanReduced * ((q11EdgeS005G007082F04AtanIndex : Rat) / 4)) = q11EdgeS005G007082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G007082F04AtanReduced = N3.frac (4468947137000000000) (22095630298350002941) := by simp only [q11EdgeS005G007082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G007082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G007082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22095630298350002941 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (88382521193400011764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4468947137000000000 : Int) * 4 - (1 : Int) * 22095630298350002941) * (88382521193400011764 : Int) = (-4219841750350002941 : Int) * 22095630298350002941 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082F04AtanReduced - ((q11EdgeS005G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4219841750350002941) (88382521193400011764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22095630298350002941 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22095630298350002941 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4468947137000000000 : Int) * (1 : Int) * (22095630298350002941 : Int) = (1117236784250000000 : Int) * 22095630298350002941 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F04AtanReduced * ((q11EdgeS005G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1117236784250000000) (22095630298350002941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (22095630298350002941 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22095630298350002941 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 22095630298350002941 + (1117236784250000000 : Int) * 1) * (22095630298350002941 : Int) = (23212867082600002941 : Int) * 1 * 22095630298350002941 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082F04AtanReduced * ((q11EdgeS005G007082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (23212867082600002941) (22095630298350002941) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (88382521193400011764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (22095630298350002941 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (92851468330400011764 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23212867082600002941 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-4219841750350002941 : Int) * 22095630298350002941 * (92851468330400011764 : Int) = (-4219841750350002941 : Int) * 88382521193400011764 * (23212867082600002941 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082F04AtanReduced - ((q11EdgeS005G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082F04AtanReduced * ((q11EdgeS005G007082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4219841750350002941) (92851468330400011764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082F04AtanRatio = N3.frac (-4219841750350002941) (92851468330400011764) := by simp only [q11EdgeS005G007082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (92851468330400011764 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (92851468330400011764 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-4219841750350002941 : Int) * 92851468330400011764 = (-4219841750350002941 : Int) * 92851468330400011764 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082F04AtanReduced - ((q11EdgeS005G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082F04AtanReduced * ((q11EdgeS005G007082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082F04AtanDown_exact : rdn q11EdgeS005G007082F04AtanRatio = q11EdgeS005G007082F04AtanDown := by
  have hBridge1 : q11EdgeS005G007082F04AtanRatio = N3.frac (-4219841750350002941) (92851468330400011764) := by simp only [q11EdgeS005G007082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (92851468330400011764 : Nat) := by decide +kernel
  have hInt3 : (-49969754441 : Int) * 92851468330400011764 ≤ (-4219841750350002941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4219841750350002941 : Int) * 1099511627776 < ((-49969754441 : Int)+1) * 92851468330400011764 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082F04AtanRatio) = N3.frac (-49969754441) 1099511627776 := root129_rdn_cert (-49969754441 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-49969754441 : Int) * 1099511627776 = (-49969754441 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082F04AtanRatio) = q11EdgeS005G007082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082F04AtanUp_exact : rup q11EdgeS005G007082F04AtanRatio = q11EdgeS005G007082F04AtanUp := by
  have hBridge1 : q11EdgeS005G007082F04AtanRatio = N3.frac (-4219841750350002941) (92851468330400011764) := by simp only [q11EdgeS005G007082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (92851468330400011764 : Nat) := by decide +kernel
  have hInt3 : ((-49969754440 : Int)-1) * 92851468330400011764 < (-4219841750350002941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4219841750350002941 : Int) * 1099511627776 ≤ (-49969754440 : Int) * 92851468330400011764 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082F04AtanRatio) = N3.frac (-49969754440) 1099511627776 := root129_rup_cert (-49969754440 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082F04AtanUp = N3.frac (-6246219305) (137438953472) := by simp only [q11EdgeS005G007082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-49969754440 : Int) * 137438953472 = (-6246219305 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082F04AtanRatio) = q11EdgeS005G007082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082F04AtanH0 : Rat := ((8941343247435802555480771476722538979020043780539211333026324501139240222611956717370584675240795637791757043726141897914133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G007082F04AtanH1 : Rat := ((2464012169527027998874907088675006684810753149469514482347500252779617567688455340749083922510609147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G007082F04AtanH2 : Rat := ((1222621492089561565430363657918762759558089451784295313939084638104696213493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G007082F04AtanH3 : Rat := ((144456618136163387308787251927792870896375023677855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G007082F04AtanH4 : Rat := ((13275711228530876368765607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G007082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082F04AtanP1 : Rat := ((2496976358893839222481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G007082F04AtanP2 : Rat := ((6234890936874734977575266764041438615795361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G007082F04AtanP3 : Rat := ((15568375269657673713791048039803448170976222164682452361646710641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G007082F04AtanP4 : Rat := ((38873864994722710462937549290801635156602001778575834094911584376242643542162629120321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G007082F04AtanP5 : Rat := ((97067121870653388053348606497976332479126572590158376588854956958691878733502012976486554525080491637136401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G007082F04AtanP6 : Rat := ((242374308536888644723144407786745569624522569570278732624005083419792511542197378269698714839155020096794866977086781455182630881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G007082F04AtanH6_exact : hsum (-q11EdgeS005G007082F04AtanDown ^ 2) 6 0 = q11EdgeS005G007082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge8 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (-2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082F04AtanH5_exact : hsum (-q11EdgeS005G007082F04AtanDown ^ 2) 5 1 = q11EdgeS005G007082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge8 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (-2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2496976358893839222481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH6)) = q11EdgeS005G007082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F04AtanDown ^ 2) 5 0 q11EdgeS005G007082F04AtanH6 q11EdgeS005G007082F04AtanH5 q11EdgeS005G007082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d61cfecb61ce9343 : q11EdgeS005G007082F04AtanH4 = N3.frac (13275711228530876368765607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanH4_exact : hsum (-q11EdgeS005G007082F04AtanDown ^ 2) 4 2 = q11EdgeS005G007082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge8 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (-2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F04AtanH4 = N3.frac (13275711228530876368765607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d61cfecb61ce9343
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2496976358893839222481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2496976358893839222481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH5) = N3.frac (-2496976358893839222481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2496976358893839222481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275711228530876368765607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH5)) = N3.frac (13275711228530876368765607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275711228530876368765607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275711228530876368765607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH5)) = q11EdgeS005G007082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F04AtanDown ^ 2) 4 1 q11EdgeS005G007082F04AtanH5 q11EdgeS005G007082F04AtanH4 q11EdgeS005G007082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_06ee0f68fdd32ace : q11EdgeS005G007082F04AtanH3 = N3.frac (144456618136163387308787251927792870896375023677855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanH3_exact : hsum (-q11EdgeS005G007082F04AtanDown ^ 2) 3 3 = q11EdgeS005G007082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge8 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (-2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F04AtanH3 = N3.frac (144456618136163387308787251927792870896375023677855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06ee0f68fdd32ace
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F04AtanH4 = N3.frac (13275711228530876368765607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d61cfecb61ce9343
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2496976358893839222481 : Int) * (13275711228530876368765607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-33149137085143084768220930159878292794614010967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH4) = N3.frac (-33149137085143084768220930159878292794614010967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-33149137085143084768220930159878292794614010967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144456618136163387308787251927792870896375023677855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH4)) = N3.frac (144456618136163387308787251927792870896375023677855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144456618136163387308787251927792870896375023677855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144456618136163387308787251927792870896375023677855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH4)) = q11EdgeS005G007082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F04AtanDown ^ 2) 3 2 q11EdgeS005G007082F04AtanH4 q11EdgeS005G007082F04AtanH3 q11EdgeS005G007082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0aca56ab072491e6 : q11EdgeS005G007082F04AtanH2 = N3.frac (1222621492089561565430363657918762759558089451784295313939084638104696213493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanH2_exact : hsum (-q11EdgeS005G007082F04AtanDown ^ 2) 2 4 = q11EdgeS005G007082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge8 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (-2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F04AtanH2 = N3.frac (1222621492089561565430363657918762759558089451784295313939084638104696213493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0aca56ab072491e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F04AtanH3 = N3.frac (144456618136163387308787251927792870896375023677855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06ee0f68fdd32ace
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2496976358893839222481 : Int) * (144456618136163387308787251927792870896375023677855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-360704760371754994172302019215954382071377750101724807837691878217858255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH3) = N3.frac (-360704760371754994172302019215954382071377750101724807837691878217858255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-360704760371754994172302019215954382071377750101724807837691878217858255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222621492089561565430363657918762759558089451784295313939084638104696213493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH3)) = N3.frac (1222621492089561565430363657918762759558089451784295313939084638104696213493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222621492089561565430363657918762759558089451784295313939084638104696213493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222621492089561565430363657918762759558089451784295313939084638104696213493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH3)) = q11EdgeS005G007082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F04AtanDown ^ 2) 2 3 q11EdgeS005G007082F04AtanH3 q11EdgeS005G007082F04AtanH2 q11EdgeS005G007082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0b25ec5ecdeebae2 : q11EdgeS005G007082F04AtanH1 = N3.frac (2464012169527027998874907088675006684810753149469514482347500252779617567688455340749083922510609147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanH1_exact : hsum (-q11EdgeS005G007082F04AtanDown ^ 2) 1 5 = q11EdgeS005G007082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge8 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (-2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F04AtanH1 = N3.frac (2464012169527027998874907088675006684810753149469514482347500252779617567688455340749083922510609147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0b25ec5ecdeebae2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F04AtanH2 = N3.frac (1222621492089561565430363657918762759558089451784295313939084638104696213493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0aca56ab072491e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2496976358893839222481 : Int) * (1222621492089561565430363657918762759558089451784295313939084638104696213493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3052856961623146291342981950826007555370573852419466941332804255046215588184494527437287901136133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH2) = N3.frac (-3052856961623146291342981950826007555370573852419466941332804255046215588184494527437287901136133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3052856961623146291342981950826007555370573852419466941332804255046215588184494527437287901136133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464012169527027998874907088675006684810753149469514482347500252779617567688455340749083922510609147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH2)) = N3.frac (2464012169527027998874907088675006684810753149469514482347500252779617567688455340749083922510609147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464012169527027998874907088675006684810753149469514482347500252779617567688455340749083922510609147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464012169527027998874907088675006684810753149469514482347500252779617567688455340749083922510609147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH2)) = q11EdgeS005G007082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F04AtanDown ^ 2) 1 4 q11EdgeS005G007082F04AtanH2 q11EdgeS005G007082F04AtanH1 q11EdgeS005G007082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3e0fc4f40acd8999 : q11EdgeS005G007082F04AtanH0 = N3.frac (8941343247435802555480771476722538979020043780539211333026324501139240222611956717370584675240795637791757043726141897914133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanH0_exact : hsum (-q11EdgeS005G007082F04AtanDown ^ 2) 0 6 = q11EdgeS005G007082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge8 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (-2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F04AtanH0 = N3.frac (8941343247435802555480771476722538979020043780539211333026324501139240222611956717370584675240795637791757043726141897914133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e0fc4f40acd8999
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F04AtanH1 = N3.frac (2464012169527027998874907088675006684810753149469514482347500252779617567688455340749083922510609147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0b25ec5ecdeebae2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2496976358893839222481 : Int) * (2464012169527027998874907088675006684810753149469514482347500252779617567688455340749083922510609147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6152580135335707676988454267897165532386791614048138931910169274103787676398022021136473874881948133647447159428166633707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH1) = N3.frac (-6152580135335707676988454267897165532386791614048138931910169274103787676398022021136473874881948133647447159428166633707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6152580135335707676988454267897165532386791614048138931910169274103787676398022021136473874881948133647447159428166633707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941343247435802555480771476722538979020043780539211333026324501139240222611956717370584675240795637791757043726141897914133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH1)) = N3.frac (8941343247435802555480771476722538979020043780539211333026324501139240222611956717370584675240795637791757043726141897914133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941343247435802555480771476722538979020043780539211333026324501139240222611956717370584675240795637791757043726141897914133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941343247435802555480771476722538979020043780539211333026324501139240222611956717370584675240795637791757043726141897914133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082F04AtanDown ^ 2)) * q11EdgeS005G007082F04AtanH1)) = q11EdgeS005G007082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F04AtanDown ^ 2) 0 5 q11EdgeS005G007082F04AtanH1 q11EdgeS005G007082F04AtanH0 q11EdgeS005G007082F04AtanH1_exact hBridge33
theorem q11EdgeS005G007082F04AtanP0_exact : (q11EdgeS005G007082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G007082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_45ac67b56abd334a : q11EdgeS005G007082F04AtanP1 = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanP1_exact : (q11EdgeS005G007082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G007082F04AtanP1 = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45ac67b56abd334a
  have hBridge2 : q11EdgeS005G007082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge10 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2496976358893839222481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F04AtanP0 * (q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2496976358893839222481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2496976358893839222481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F04AtanP0 * (q11EdgeS005G007082F04AtanDown ^ 2)) = q11EdgeS005G007082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04AtanDown ^ 2) 0 q11EdgeS005G007082F04AtanP0 q11EdgeS005G007082F04AtanP1 q11EdgeS005G007082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_401ba47e323aaca1 : q11EdgeS005G007082F04AtanP2 = N3.frac (6234890936874734977575266764041438615795361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanP2_exact : (q11EdgeS005G007082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G007082F04AtanP2 = N3.frac (6234890936874734977575266764041438615795361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_401ba47e323aaca1
  have hBridge2 : q11EdgeS005G007082F04AtanP1 = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45ac67b56abd334a
  have hBridge3 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge10 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2496976358893839222481 : Int) * (2496976358893839222481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6234890936874734977575266764041438615795361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F04AtanP1 * (q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (6234890936874734977575266764041438615795361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6234890936874734977575266764041438615795361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6234890936874734977575266764041438615795361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F04AtanP1 * (q11EdgeS005G007082F04AtanDown ^ 2)) = q11EdgeS005G007082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04AtanDown ^ 2) 1 q11EdgeS005G007082F04AtanP1 q11EdgeS005G007082F04AtanP2 q11EdgeS005G007082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83d1158a8e1dbd0e : q11EdgeS005G007082F04AtanP3 = N3.frac (15568375269657673713791048039803448170976222164682452361646710641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanP3_exact : (q11EdgeS005G007082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G007082F04AtanP3 = N3.frac (15568375269657673713791048039803448170976222164682452361646710641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83d1158a8e1dbd0e
  have hBridge2 : q11EdgeS005G007082F04AtanP2 = N3.frac (6234890936874734977575266764041438615795361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_401ba47e323aaca1
  have hBridge3 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge10 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6234890936874734977575266764041438615795361 : Int) * (2496976358893839222481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15568375269657673713791048039803448170976222164682452361646710641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F04AtanP2 * (q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (15568375269657673713791048039803448170976222164682452361646710641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15568375269657673713791048039803448170976222164682452361646710641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15568375269657673713791048039803448170976222164682452361646710641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F04AtanP2 * (q11EdgeS005G007082F04AtanDown ^ 2)) = q11EdgeS005G007082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04AtanDown ^ 2) 2 q11EdgeS005G007082F04AtanP2 q11EdgeS005G007082F04AtanP3 q11EdgeS005G007082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_85b08ccd93c19fee : q11EdgeS005G007082F04AtanP4 = N3.frac (38873864994722710462937549290801635156602001778575834094911584376242643542162629120321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanP4_exact : (q11EdgeS005G007082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G007082F04AtanP4 = N3.frac (38873864994722710462937549290801635156602001778575834094911584376242643542162629120321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_85b08ccd93c19fee
  have hBridge2 : q11EdgeS005G007082F04AtanP3 = N3.frac (15568375269657673713791048039803448170976222164682452361646710641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83d1158a8e1dbd0e
  have hBridge3 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge10 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15568375269657673713791048039803448170976222164682452361646710641 : Int) * (2496976358893839222481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (38873864994722710462937549290801635156602001778575834094911584376242643542162629120321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F04AtanP3 * (q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (38873864994722710462937549290801635156602001778575834094911584376242643542162629120321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38873864994722710462937549290801635156602001778575834094911584376242643542162629120321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (38873864994722710462937549290801635156602001778575834094911584376242643542162629120321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F04AtanP3 * (q11EdgeS005G007082F04AtanDown ^ 2)) = q11EdgeS005G007082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04AtanDown ^ 2) 3 q11EdgeS005G007082F04AtanP3 q11EdgeS005G007082F04AtanP4 q11EdgeS005G007082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51cd653369b8cddb : q11EdgeS005G007082F04AtanP5 = N3.frac (97067121870653388053348606497976332479126572590158376588854956958691878733502012976486554525080491637136401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanP5_exact : (q11EdgeS005G007082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G007082F04AtanP5 = N3.frac (97067121870653388053348606497976332479126572590158376588854956958691878733502012976486554525080491637136401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51cd653369b8cddb
  have hBridge2 : q11EdgeS005G007082F04AtanP4 = N3.frac (38873864994722710462937549290801635156602001778575834094911584376242643542162629120321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_85b08ccd93c19fee
  have hBridge3 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge10 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38873864994722710462937549290801635156602001778575834094911584376242643542162629120321 : Int) * (2496976358893839222481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (97067121870653388053348606497976332479126572590158376588854956958691878733502012976486554525080491637136401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F04AtanP4 * (q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (97067121870653388053348606497976332479126572590158376588854956958691878733502012976486554525080491637136401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97067121870653388053348606497976332479126572590158376588854956958691878733502012976486554525080491637136401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (97067121870653388053348606497976332479126572590158376588854956958691878733502012976486554525080491637136401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F04AtanP4 * (q11EdgeS005G007082F04AtanDown ^ 2)) = q11EdgeS005G007082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04AtanDown ^ 2) 4 q11EdgeS005G007082F04AtanP4 q11EdgeS005G007082F04AtanP5 q11EdgeS005G007082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5e7d68b676c4682d : q11EdgeS005G007082F04AtanP6 = N3.frac (242374308536888644723144407786745569624522569570278732624005083419792511542197378269698714839155020096794866977086781455182630881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanP6_exact : (q11EdgeS005G007082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G007082F04AtanP6 = N3.frac (242374308536888644723144407786745569624522569570278732624005083419792511542197378269698714839155020096794866977086781455182630881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e7d68b676c4682d
  have hBridge2 : q11EdgeS005G007082F04AtanP5 = N3.frac (97067121870653388053348606497976332479126572590158376588854956958691878733502012976486554525080491637136401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51cd653369b8cddb
  have hBridge3 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49969754441 : Int) * (-49969754441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2496976358893839222481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F04AtanDown ^ 2) = (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanDown) := pow_two q11EdgeS005G007082F04AtanDown
  have hBridge10 : (q11EdgeS005G007082F04AtanDown ^ 2) = N3.frac (2496976358893839222481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97067121870653388053348606497976332479126572590158376588854956958691878733502012976486554525080491637136401 : Int) * (2496976358893839222481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (242374308536888644723144407786745569624522569570278732624005083419792511542197378269698714839155020096794866977086781455182630881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F04AtanP5 * (q11EdgeS005G007082F04AtanDown ^ 2)) = N3.frac (242374308536888644723144407786745569624522569570278732624005083419792511542197378269698714839155020096794866977086781455182630881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242374308536888644723144407786745569624522569570278732624005083419792511542197378269698714839155020096794866977086781455182630881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (242374308536888644723144407786745569624522569570278732624005083419792511542197378269698714839155020096794866977086781455182630881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F04AtanP5 * (q11EdgeS005G007082F04AtanDown ^ 2)) = q11EdgeS005G007082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F04AtanDown ^ 2) 5 q11EdgeS005G007082F04AtanP5 q11EdgeS005G007082F04AtanP6 q11EdgeS005G007082F04AtanP5_exact hBridge19
def q11EdgeS005G007082F04AtanSeries : QI := ⟨((-7021873283374897350091278882181614045852242128834883106703016436809119955912155652802590199841113760573004772307150635753876924179250604811094022356593515545329 : Rat) / (45045 * 2 ^ 520)), ((-7021873283234278102710399176978245719486870701244149751199987494424740803922459651897780273408364444443028413114852210088544453670520101709435107856811171396879 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G007082F04AtanShifted : QI := ⟨((2942549426071113432848768852111234365618309194890080065559413807473131808448760572024884355491522859297249164262879198187388086862877211335090376924410292807993959589399378399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2942549426084523929340211009456429338703400895356746736642380674488906949607424284280726823670166728029495282637312109687773827415336905086610636252225308636030019646502848033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G007082F04AtanPositive : QI := ⟨((20218823552375973000632757618408969118226031918575179821245401652183710204577277368327879124029720623457181543360540984722455388044395190320493135726389635507454900085643164127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20218823552389383497197924715720504946578495683988646094234167839681490272457078510421666765637888774851786112389384072602271973940117855771318490714759355100534551905378354721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G007082F04AtanValue : QI := ⟨((1507687331175 : Rat) / 1099511627776), ((1507687331177 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fadd1336010d7b31 : q11EdgeS005G007082F04AtanSeries.lo = N3.frac (-7021873283374897350091278882181614045852242128834883106703016436809119955912155652802590199841113760573004772307150635753876924179250604811094022356593515545329) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c7dd5de68fa3b99 : q11EdgeS005G007082F04AtanSeries.hi = N3.frac (-7021873283234278102710399176978245719486870701244149751199987494424740803922459651897780273408364444443028413114852210088544453670520101709435107856811171396879) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanSeries_exact : atser q11EdgeS005G007082F04AtanRatio = q11EdgeS005G007082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082F04AtanRatio q11EdgeS005G007082F04AtanDown q11EdgeS005G007082F04AtanUp q11EdgeS005G007082F04AtanH0 q11EdgeS005G007082F04AtanP6 q11EdgeS005G007082F04AtanSeries
    q11EdgeS005G007082F04AtanDown_exact q11EdgeS005G007082F04AtanUp_exact q11EdgeS005G007082F04AtanH0_exact q11EdgeS005G007082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F04AtanDown = N3.frac (-49969754441) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082F04AtanUp = N3.frac (-6246219305) (137438953472) := by simp only [q11EdgeS005G007082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082F04AtanH0 = N3.frac (8941343247435802555480771476722538979020043780539211333026324501139240222611956717370584675240795637791757043726141897914133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e0fc4f40acd8999
  have hBridge7 : q11EdgeS005G007082F04AtanP6 = N3.frac (242374308536888644723144407786745569624522569570278732624005083419792511542197378269698714839155020096794866977086781455182630881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e7d68b676c4682d
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-49969754441 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-49969754441 : Int) * (8941343247435802555480771476722538979020043780539211333026324501139240222611956717370584675240795637791757043726141897914133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-446796726447060556609134429389062220271682438530613684883129708710709658673229652797528555418380290565918078968927410291090916113414653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanH0) = N3.frac (-446796726447060556609134429389062220271682438530613684883129708710709658673229652797528555418380290565918078968927410291090916113414653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G007082F04AtanDown) = N3.frac (49969754441) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-49969754441) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (49969754441 : Int) * (242374308536888644723144407786745569624522569570278732624005083419792511542197378269698714839155020096794866977086781455182630881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12111384680395495566976816486486044408682061373289167161146229600422752320934261201690834251565859166169259553994286442862508711931913492521 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G007082F04AtanDown) * q11EdgeS005G007082F04AtanP6) = N3.frac (12111384680395495566976816486486044408682061373289167161146229600422752320934261201690834251565859166169259553994286442862508711931913492521) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12111384680395495566976816486486044408682061373289167161146229600422752320934261201690834251565859166169259553994286442862508711931913492521 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12111384680395495566976816486486044408682061373289167161146229600422752320934261201690834251565859166169259553994286442862508711931913492521 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G007082F04AtanDown) * q11EdgeS005G007082F04AtanP6) / (13 : Rat)) = N3.frac (12111384680395495566976816486486044408682061373289167161146229600422752320934261201690834251565859166169259553994286442862508711931913492521) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-446796726447060556609134429389062220271682438530613684883129708710709658673229652797528555418380290565918078968927410291090916113414653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12111384680395495566976816486486044408682061373289167161146229600422752320934261201690834251565859166169259553994286442862508711931913492521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7021873283374897350091278882181614045852242128834883106703016436809119955912155652802590199841113760573004772307150635753876924179250604811094022356593515545329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanH0) - (((-q11EdgeS005G007082F04AtanDown) * q11EdgeS005G007082F04AtanP6) / (13 : Rat))) = N3.frac (-7021873283374897350091278882181614045852242128834883106703016436809119955912155652802590199841113760573004772307150635753876924179250604811094022356593515545329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-446796726447060556609134429389062220271682438530613684883129708710709658673229652797528555418380290565918078968927410291090916113414653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12111384680395495566976816486486044408682061373289167161146229600422752320934261201690834251565859166169259553994286442862508711931913492521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7021873283374897266159383047040829766702903877486595354536331119915191529168784521872916615766683632855523408955746614200908214998845555773908648668433012374799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanH0) + (((-q11EdgeS005G007082F04AtanDown) * q11EdgeS005G007082F04AtanP6) / (13 : Rat))) = N3.frac (-7021873283374897266159383047040829766702903877486595354536331119915191529168784521872916615766683632855523408955746614200908214998845555773908648668433012374799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-6246219305 : Int) * 1099511627776 - (-49969754441 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G007082F04AtanUp - q11EdgeS005G007082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7021873283374897266159383047040829766702903877486595354536331119915191529168784521872916615766683632855523408955746614200908214998845555773908648668433012374799 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7021873283234278102710399176978245719486870701244149751199987494424740803922459651897780273408364444443028413114852210088544453670520101709435107856811171396879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanH0) + (((-q11EdgeS005G007082F04AtanDown) * q11EdgeS005G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G007082F04AtanUp - q11EdgeS005G007082F04AtanDown)) = N3.frac (-7021873283234278102710399176978245719486870701244149751199987494424740803922459651897780273408364444443028413114852210088544453670520101709435107856811171396879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G007082F04AtanSeries.lo = N3.frac (-7021873283374897350091278882181614045852242128834883106703016436809119955912155652802590199841113760573004772307150635753876924179250604811094022356593515545329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fadd1336010d7b31
  have hBridge53 : q11EdgeS005G007082F04AtanSeries.hi = N3.frac (-7021873283234278102710399176978245719486870701244149751199987494424740803922459651897780273408364444443028413114852210088544453670520101709435107856811171396879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c7dd5de68fa3b99
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7021873283374897350091278882181614045852242128834883106703016436809119955912155652802590199841113760573004772307150635753876924179250604811094022356593515545329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7021873283374897350091278882181614045852242128834883106703016436809119955912155652802590199841113760573004772307150635753876924179250604811094022356593515545329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanH0) - (((-q11EdgeS005G007082F04AtanDown) * q11EdgeS005G007082F04AtanP6) / (13 : Rat))) = q11EdgeS005G007082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7021873283234278102710399176978245719486870701244149751199987494424740803922459651897780273408364444443028413114852210088544453670520101709435107856811171396879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7021873283234278102710399176978245719486870701244149751199987494424740803922459651897780273408364444443028413114852210088544453670520101709435107856811171396879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G007082F04AtanDown * q11EdgeS005G007082F04AtanH0) + (((-q11EdgeS005G007082F04AtanDown) * q11EdgeS005G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G007082F04AtanUp - q11EdgeS005G007082F04AtanDown)) = q11EdgeS005G007082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_38aaed8f22f0ac99 : q11EdgeS005G007082F04AtanShifted.lo = N3.frac (2942549426071113432848768852111234365618309194890080065559413807473131808448760572024884355491522859297249164262879198187388086862877211335090376924410292807993959589399378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c1c030043a1bd20 : q11EdgeS005G007082F04AtanShifted.hi = N3.frac (2942549426084523929340211009456429338703400895356746736642380674488906949607424284280726823670166728029495282637312109687773827415336905086610636252225308636030019646502848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanShifted_exact : atanS q11EdgeS005G007082F04AtanReduced = q11EdgeS005G007082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082F04AtanReduced q11EdgeS005G007082F04AtanRatio q11EdgeS005G007082F04AtanIndex q11EdgeS005G007082F04AtanSeries q11EdgeS005G007082F04AtanShifted
    q11EdgeS005G007082F04AtanIndex_exact q11EdgeS005G007082F04AtanRatio_exact q11EdgeS005G007082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082F04AtanSeries.lo = N3.frac (-7021873283374897350091278882181614045852242128834883106703016436809119955912155652802590199841113760573004772307150635753876924179250604811094022356593515545329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fadd1336010d7b31
  have hBridge9 : q11EdgeS005G007082F04AtanSeries.hi = N3.frac (-7021873283234278102710399176978245719486870701244149751199987494424740803922459651897780273408364444443028413114852210088544453670520101709435107856811171396879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c7dd5de68fa3b99
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7021873283374897350091278882181614045852242128834883106703016436809119955912155652802590199841113760573004772307150635753876924179250604811094022356593515545329 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2942549426071113432848768852111234365618309194890080065559413807473131808448760572024884355491522859297249164262879198187388086862877211335090376924410292807993959589399378399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G007082F04AtanSeries.lo) = N3.frac (2942549426071113432848768852111234365618309194890080065559413807473131808448760572024884355491522859297249164262879198187388086862877211335090376924410292807993959589399378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7021873283234278102710399176978245719486870701244149751199987494424740803922459651897780273408364444443028413114852210088544453670520101709435107856811171396879 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2942549426084523929340211009456429338703400895356746736642380674488906949607424284280726823670166728029495282637312109687773827415336905086610636252225308636030019646502848033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G007082F04AtanSeries.hi) = N3.frac (2942549426084523929340211009456429338703400895356746736642380674488906949607424284280726823670166728029495282637312109687773827415336905086610636252225308636030019646502848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082F04AtanShifted.lo = N3.frac (2942549426071113432848768852111234365618309194890080065559413807473131808448760572024884355491522859297249164262879198187388086862877211335090376924410292807993959589399378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38aaed8f22f0ac99
  have hBridge21 : q11EdgeS005G007082F04AtanShifted.hi = N3.frac (2942549426084523929340211009456429338703400895356746736642380674488906949607424284280726823670166728029495282637312109687773827415336905086610636252225308636030019646502848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c1c030043a1bd20
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2942549426071113432848768852111234365618309194890080065559413807473131808448760572024884355491522859297249164262879198187388086862877211335090376924410292807993959589399378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2942549426071113432848768852111234365618309194890080065559413807473131808448760572024884355491522859297249164262879198187388086862877211335090376924410292807993959589399378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G007082F04AtanSeries.lo) = q11EdgeS005G007082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2942549426084523929340211009456429338703400895356746736642380674488906949607424284280726823670166728029495282637312109687773827415336905086610636252225308636030019646502848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2942549426084523929340211009456429338703400895356746736642380674488906949607424284280726823670166728029495282637312109687773827415336905086610636252225308636030019646502848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G007082F04AtanSeries.hi) = q11EdgeS005G007082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_40676ec47305ebb1 : q11EdgeS005G007082F04AtanPositive.lo = N3.frac (20218823552375973000632757618408969118226031918575179821245401652183710204577277368327879124029720623457181543360540984722455388044395190320493135726389635507454900085643164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bed53b40932ab5d : q11EdgeS005G007082F04AtanPositive.hi = N3.frac (20218823552389383497197924715720504946578495683988646094234167839681490272457078510421666765637888774851786112389384072602271973940117855771318490714759355100534551905378354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F04AtanPositive_exact : atanP q11EdgeS005G007082F04AtanMagnitude = q11EdgeS005G007082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082F04AtanMagnitude q11EdgeS005G007082F04AtanReduced q11EdgeS005G007082F04AtanShifted q11EdgeS005G007082F04AtanPositive
    q11EdgeS005G007082F04AtanReduced_exact q11EdgeS005G007082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F04AtanMagnitude = N3.frac (22095630298350002941) (4468947137000000000) := by simp only [q11EdgeS005G007082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4468947137000000000 < (22095630298350002941 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G007082F04AtanShifted.lo = N3.frac (2942549426071113432848768852111234365618309194890080065559413807473131808448760572024884355491522859297249164262879198187388086862877211335090376924410292807993959589399378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38aaed8f22f0ac99
  have hBridge24 : q11EdgeS005G007082F04AtanShifted.hi = N3.frac (2942549426084523929340211009456429338703400895356746736642380674488906949607424284280726823670166728029495282637312109687773827415336905086610636252225308636030019646502848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c1c030043a1bd20
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2942549426084523929340211009456429338703400895356746736642380674488906949607424284280726823670166728029495282637312109687773827415336905086610636252225308636030019646502848033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20218823552375973000632757618408969118226031918575179821245401652183710204577277368327879124029720623457181543360540984722455388044395190320493135726389635507454900085643164127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082F04AtanShifted.hi) = N3.frac (20218823552375973000632757618408969118226031918575179821245401652183710204577277368327879124029720623457181543360540984722455388044395190320493135726389635507454900085643164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2942549426071113432848768852111234365618309194890080065559413807473131808448760572024884355491522859297249164262879198187388086862877211335090376924410292807993959589399378399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20218823552389383497197924715720504946578495683988646094234167839681490272457078510421666765637888774851786112389384072602271973940117855771318490714759355100534551905378354721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082F04AtanShifted.lo) = N3.frac (20218823552389383497197924715720504946578495683988646094234167839681490272457078510421666765637888774851786112389384072602271973940117855771318490714759355100534551905378354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G007082F04AtanPositive.lo = N3.frac (20218823552375973000632757618408969118226031918575179821245401652183710204577277368327879124029720623457181543360540984722455388044395190320493135726389635507454900085643164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40676ec47305ebb1
  have hBridge46 : q11EdgeS005G007082F04AtanPositive.hi = N3.frac (20218823552389383497197924715720504946578495683988646094234167839681490272457078510421666765637888774851786112389384072602271973940117855771318490714759355100534551905378354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bed53b40932ab5d
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20218823552375973000632757618408969118226031918575179821245401652183710204577277368327879124029720623457181543360540984722455388044395190320493135726389635507454900085643164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20218823552375973000632757618408969118226031918575179821245401652183710204577277368327879124029720623457181543360540984722455388044395190320493135726389635507454900085643164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082F04AtanShifted.hi) = q11EdgeS005G007082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20218823552389383497197924715720504946578495683988646094234167839681490272457078510421666765637888774851786112389384072602271973940117855771318490714759355100534551905378354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20218823552389383497197924715720504946578495683988646094234167839681490272457078510421666765637888774851786112389384072602271973940117855771318490714759355100534551905378354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082F04AtanShifted.lo) = q11EdgeS005G007082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G007082F04AtanValue_exact : atanI q11EdgeS005G007082F04AtanArgument = q11EdgeS005G007082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082F04AtanArgument q11EdgeS005G007082F04AtanMagnitude q11EdgeS005G007082F04AtanPositive q11EdgeS005G007082F04AtanValue
    q11EdgeS005G007082F04AtanMagnitude_exact q11EdgeS005G007082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F04AtanArgument = N3.frac (22095630298350002941) (4468947137000000000) := by simp only [q11EdgeS005G007082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4468947137000000000 ≤ (22095630298350002941 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082F04AtanPositive.lo = N3.frac (20218823552375973000632757618408969118226031918575179821245401652183710204577277368327879124029720623457181543360540984722455388044395190320493135726389635507454900085643164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40676ec47305ebb1
  have hBridge10 : q11EdgeS005G007082F04AtanPositive.hi = N3.frac (20218823552389383497197924715720504946578495683988646094234167839681490272457078510421666765637888774851786112389384072602271973940117855771318490714759355100534551905378354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bed53b40932ab5d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1507687331175 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20218823552375973000632757618408969118226031918575179821245401652183710204577277368327879124029720623457181543360540984722455388044395190320493135726389635507454900085643164127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10725184591324475926698667477415493761423739610813267593356737239426669818924663272564905446900171165827029855178015580275677140451302365870474580475279376072957197164899991552 rfl
  have hInt13 : (20218823552375973000632757618408969118226031918575179821245401652183710204577277368327879124029720623457181543360540984722455388044395190320493135726389635507454900085643164127 : Int) * 1099511627776 < ((1507687331175 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4019803401943695126775745511944426619736124485587717750870748728162364866980193259906784683981864110059139213474578759585341991659638387138243772051064815927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G007082F04AtanPositive.lo) = N3.frac (1507687331175) 1099511627776 := root129_rdn_cert (1507687331175 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1507687331177 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20218823552389383497197924715720504946578495683988646094234167839681490272457078510421666765637888774851786112389384072602271973940117855771318490714759355100534551905378354721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10725193505707636899668006502417540350082386998766573626683034092805561987744129421962285833420610086691079835348772254943608894034824558817188166244623501213317128443444330495 rfl
  have hInt17 : (20218823552389383497197924715720504946578495683988646094234167839681490272457078510421666765637888774851786112389384072602271973940117855771318490714759355100534551905378354721 : Int) * 1099511627776 ≤ (1507687331177 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4019794487560534153806406486942380031077477097634411717544451874783472698160727110509404297461425189195089233303822084917410238076116194191530186281720690786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G007082F04AtanPositive.hi) = N3.frac (1507687331177) 1099511627776 := root129_rup_cert (1507687331177 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082F04AtanValue.lo = N3.frac (1507687331175) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082F04AtanValue.hi = N3.frac (1507687331177) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1507687331175 : Int) * 1099511627776 = (1507687331175 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082F04AtanPositive.lo) = q11EdgeS005G007082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1507687331177 : Int) * 1099511627776 = (1507687331177 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082F04AtanPositive.hi) = q11EdgeS005G007082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082F04 : EV := ⟨⟨((1603446129529 : Rat) / 274877906944), ((6413784518125 : Rat) / 1099511627776)⟩, ⟨((3855716049085 : Rat) / 2199023255552), ((3855716049087 : Rat) / 2199023255552)⟩, ⟨((1507687331175 : Rat) / 1099511627776), ((1507687331177 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082F04AtU_exact : edge q11EdgeS005G007082F04U q11EdgeS005G007082Y = q11EdgeS005G007082F04 := by
  refine q11Edge082_exact q11EdgeS005G007082F04U q11EdgeS005G007082Y q11EdgeS005G007082F04LogArgument q11EdgeS005G007082F04AtanArgument q11EdgeS005G007082F04LogValue q11EdgeS005G007082F04AtanValue q11EdgeS005G007082F04
    q11EdgeS005G007082F04LogArgument_exact q11EdgeS005G007082F04AtanArgument_exact q11EdgeS005G007082F04LogValue_exact q11EdgeS005G007082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F04U = N3.frac (22095630298350002941) (3904186467964045000) := by simp only [q11EdgeS005G007082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 3904186467964045000 ≤ (22095630298350002941 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082F04LogValue.lo = N3.frac (3855716049085) (1099511627776) := by simp only [q11EdgeS005G007082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082F04LogValue.hi = N3.frac (3855716049087) (1099511627776) := by simp only [q11EdgeS005G007082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3855716049085 : Int) * (2199023255552 : Int) = (3855716049085 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.lo) = N3.frac (3855716049085) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3855716049087 : Int) * (2199023255552 : Int) = (3855716049087 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.hi) = N3.frac (3855716049087) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082F04AtanValue.lo = N3.frac (1507687331175) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082F04AtanValue.hi = N3.frac (1507687331177) (1099511627776) := by simp only [q11EdgeS005G007082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3855716049085 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1656692793533 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.lo) - (1 : Rat)) = N3.frac (1656692793533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (22095630298350002941 : Int) * (1656692793533 : Int) * (8585396837064358389182627840000 : Int) = (36605671483845860612904055780553 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.lo) - (1 : Rat))) = N3.frac (36605671483845860612904055780553) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (1507687331175 : Int) * (13414682557913059983097856 : Int) = (21055546819205272174921875 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082F04AtanValue.lo) = N3.frac (21055546819205272174921875) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((36605671483845860612904055780553 : Int) * 13414682557913059983097856 + (21055546819205272174921875 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (50081221448137234804854055780553 : Int) * 8585396837064358389182627840000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F04AtanValue.lo)) = N3.frac (50081221448137234804854055780553) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3855716049087 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1656692793535 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.hi) - (1 : Rat)) = N3.frac (1656692793535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1717079367412871677836525568000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (22095630298350002941 : Int) * (1656692793535 : Int) * (1717079367412871677836525568000 : Int) = (7321134296778010374700151157287 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.hi) - (1 : Rat))) = N3.frac (7321134296778010374700151157287) (1717079367412871677836525568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (1507687331177 : Int) * (13414682557913059983097856 : Int) = (21055546819233203094528125 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082F04AtanValue.hi) = N3.frac (21055546819233203094528125) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1717079367412871677836525568000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1717079367412871677836525568000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7321134296778010374700151157287 : Int) * 13414682557913059983097856 + (21055546819233203094528125 : Int) * 1717079367412871677836525568000) * (1717079367412871677836525568000 : Int) = (10016244289639860370799751157287 : Int) * 1717079367412871677836525568000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F04AtanValue.hi)) = N3.frac (10016244289639860370799751157287) (1717079367412871677836525568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt79 : (6413784518116 : Int) * 8585396837064358389182627840000 ≤ (50081221448137234804854055780553 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (50081221448137234804854055780553 : Int) * 1099511627776 < ((6413784518116 : Int)+1) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F04AtanValue.lo))) = N3.frac (6413784518116) 1099511627776 := root129_rdn_cert (6413784518116 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1717079367412871677836525568000 : Nat) := by decide +kernel
  have hInt83 : ((6413784518125 : Int)-1) * 1717079367412871677836525568000 < (10016244289639860370799751157287 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10016244289639860370799751157287 : Int) * 1099511627776 ≤ (6413784518125 : Int) * 1717079367412871677836525568000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F04AtanValue.hi))) = N3.frac (6413784518125) 1099511627776 := root129_rup_cert (6413784518125 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082F04.g.lo = N3.frac (1603446129529) (274877906944) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (6413784518116 : Int) * 274877906944 = (1603446129529 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F04AtanValue.lo))) = q11EdgeS005G007082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082F04.g.hi = N3.frac (6413784518125) (1099511627776) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6413784518125 : Int) * 1099511627776 = (6413784518125 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F04AtanValue.hi))) = q11EdgeS005G007082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082F04.l.lo = N3.frac (3855716049085) (2199023255552) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3855716049085 : Int) * 2199023255552 = (3855716049085 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.lo) = q11EdgeS005G007082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082F04.l.hi = N3.frac (3855716049087) (2199023255552) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3855716049087 : Int) * 2199023255552 = (3855716049087 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F04LogValue.hi) = q11EdgeS005G007082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082F04.a.lo = N3.frac (1507687331175) (1099511627776) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1507687331175 : Int) * 1099511627776 = (1507687331175 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082F04AtanValue.lo = q11EdgeS005G007082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082F04.a.hi = N3.frac (1507687331177) (1099511627776) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1507687331177 : Int) * 1099511627776 = (1507687331177 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082F04AtanValue.hi = q11EdgeS005G007082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082F04_exact : edge (q11EdgeS005G007082X + frequencyEdge 4) q11EdgeS005G007082Y = q11EdgeS005G007082F04 := by
  rw [q11EdgeS005G007082F04U_exact]
  exact q11EdgeS005G007082F04AtU_exact

end Li2Lean.P0.Q11Data
end
