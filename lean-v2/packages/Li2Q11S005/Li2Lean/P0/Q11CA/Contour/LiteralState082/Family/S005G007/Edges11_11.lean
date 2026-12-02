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

def q11EdgeS005G007082F02U : Rat := ((14287257362421912941 : Rat) / 3904186467964045000)
def q11EdgeS005G007082F02LogArgument : Rat := ((224097211453379653358028653813783269481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082F02AtanArgument : Rat := ((14287257362421912941 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082F02U_exact : q11EdgeS005G007082X + frequencyEdge 2 = q11EdgeS005G007082F02U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 2 + (5 : Int) * 3904186467964045000) * (3904186467964045000 : Int) = (14287257362421912941 : Int) * 3904186467964045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X + frequencyEdge 2) = N3.frac (14287257362421912941) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082F02U = N3.frac (14287257362421912941) (3904186467964045000) := by simp only [q11EdgeS005G007082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14287257362421912941 : Int) * 3904186467964045000 = (14287257362421912941 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X + frequencyEdge 2) = q11EdgeS005G007082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082F02LogArgument_exact : q11EdgeS005G007082F02U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082F02LogArgument := by
  have hBridge1 : q11EdgeS005G007082F02U = N3.frac (14287257362421912941) (3904186467964045000) := by simp only [q11EdgeS005G007082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14287257362421912941 : Int) * (14287257362421912941 : Int) * (15242671976633564975087412762025000000 : Int) = (204125722940079156589028653813783269481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F02U * q11EdgeS005G007082F02U) = N3.frac (204125722940079156589028653813783269481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02U ^ 2) = (q11EdgeS005G007082F02U * q11EdgeS005G007082F02U) := pow_two q11EdgeS005G007082F02U
  have hBridge8 : (q11EdgeS005G007082F02U ^ 2) = N3.frac (204125722940079156589028653813783269481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((204125722940079156589028653813783269481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (224097211453379653358028653813783269481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082F02U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (224097211453379653358028653813783269481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082F02LogArgument = N3.frac (224097211453379653358028653813783269481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (224097211453379653358028653813783269481 : Int) * 15242671976633564975087412762025000000 = (224097211453379653358028653813783269481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082F02U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082F02AtanArgument_exact : q11EdgeS005G007082F02U / q11EdgeS005G007082Y = q11EdgeS005G007082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G007082F02U = N3.frac (14287257362421912941) (3904186467964045000) := by simp only [q11EdgeS005G007082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14287257362421912941 : Int) * 780837293592809 * (4468947137000000000 : Int) = (14287257362421912941 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F02U / q11EdgeS005G007082Y) = N3.frac (14287257362421912941) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082F02AtanArgument = N3.frac (14287257362421912941) (4468947137000000000) := by simp only [q11EdgeS005G007082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14287257362421912941 : Int) * 4468947137000000000 = (14287257362421912941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082F02U / q11EdgeS005G007082Y) = q11EdgeS005G007082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082F02LogK : Int := 4
def q11EdgeS005G007082F02LogDown : Rat := ((1010311258595 : Rat) / 1099511627776)
def q11EdgeS005G007082F02LogUp : Rat := ((252577814649 : Rat) / 274877906944)
def q11EdgeS005G007082F02LogY : Rat := ((-89200369181 : Rat) / 2109822886371)
theorem q11EdgeS005G007082F02LogK_exact : logRed q11EdgeS005G007082F02LogArgument = q11EdgeS005G007082F02LogK := by
  have hBridge1 : q11EdgeS005G007082F02LogArgument = N3.frac (224097211453379653358028653813783269481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3136068537862293781451884031256168921 : Int) * 224097211453379653358028653813783269481 + (-46106366084565685887544829753388513512 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082F02LogArgument.num = (224097211453379653358028653813783269481 : Int) ∧ q11EdgeS005G007082F02LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (3136068537862293781451884031256168921) (-46106366084565685887544829753388513512) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 224097211453379653358028653813783269481 := by decide +kernel
  have hInt6 : (224097211453379653358028653813783269481 : Nat) < 2 ^ (127 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 224097211453379653358028653813783269481 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 15242671976633564975087412762025000000 := by decide +kernel
  have hInt9 : (15242671976633564975087412762025000000 : Nat) < 2 ^ (123 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 15242671976633564975087412762025000000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (243882751626137039601398604192400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (224097211453379653358028653813783269481 : Int) * 1 * (243882751626137039601398604192400000000 : Int) = (224097211453379653358028653813783269481 : Int) * 15242671976633564975087412762025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F02LogArgument / pow2z (4 : Int)) = N3.frac (224097211453379653358028653813783269481) (243882751626137039601398604192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (243882751626137039601398604192400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (224097211453379653358028653813783269481 : Int) * 3 ≤ (4 : Int) * 243882751626137039601398604192400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (243882751626137039601398604192400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 243882751626137039601398604192400000000 ≤ (224097211453379653358028653813783269481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 123 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 224097211453379653358028653813783269481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G007082F02LogDown_exact : rdn (q11EdgeS005G007082F02LogArgument / pow2z q11EdgeS005G007082F02LogK) = q11EdgeS005G007082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G007082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F02LogArgument = N3.frac (224097211453379653358028653813783269481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (243882751626137039601398604192400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (224097211453379653358028653813783269481 : Int) * 1 * (243882751626137039601398604192400000000 : Int) = (224097211453379653358028653813783269481 : Int) * 15242671976633564975087412762025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F02LogArgument / pow2z q11EdgeS005G007082F02LogK) = N3.frac (224097211453379653358028653813783269481) (243882751626137039601398604192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (243882751626137039601398604192400000000 : Nat) := by decide +kernel
  have hInt17 : (1010311258595 : Int) * 243882751626137039601398604192400000000 ≤ (224097211453379653358028653813783269481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (224097211453379653358028653813783269481 : Int) * 1099511627776 < ((1010311258595 : Int)+1) * 243882751626137039601398604192400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082F02LogArgument / pow2z q11EdgeS005G007082F02LogK)) = N3.frac (1010311258595) 1099511627776 := root129_rdn_cert (1010311258595 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082F02LogDown = N3.frac (1010311258595) (1099511627776) := by simp only [q11EdgeS005G007082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1010311258595 : Int) * 1099511627776 = (1010311258595 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082F02LogArgument / pow2z q11EdgeS005G007082F02LogK)) = q11EdgeS005G007082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082F02LogUp_exact : rup (q11EdgeS005G007082F02LogArgument / pow2z q11EdgeS005G007082F02LogK) = q11EdgeS005G007082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G007082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F02LogArgument = N3.frac (224097211453379653358028653813783269481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (243882751626137039601398604192400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (224097211453379653358028653813783269481 : Int) * 1 * (243882751626137039601398604192400000000 : Int) = (224097211453379653358028653813783269481 : Int) * 15242671976633564975087412762025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F02LogArgument / pow2z q11EdgeS005G007082F02LogK) = N3.frac (224097211453379653358028653813783269481) (243882751626137039601398604192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (243882751626137039601398604192400000000 : Nat) := by decide +kernel
  have hInt17 : ((1010311258596 : Int)-1) * 243882751626137039601398604192400000000 < (224097211453379653358028653813783269481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (224097211453379653358028653813783269481 : Int) * 1099511627776 ≤ (1010311258596 : Int) * 243882751626137039601398604192400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082F02LogArgument / pow2z q11EdgeS005G007082F02LogK)) = N3.frac (1010311258596) 1099511627776 := root129_rup_cert (1010311258596 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082F02LogUp = N3.frac (252577814649) (274877906944) := by simp only [q11EdgeS005G007082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1010311258596 : Int) * 274877906944 = (252577814649 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082F02LogArgument / pow2z q11EdgeS005G007082F02LogK)) = q11EdgeS005G007082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082F02LogY_exact : logCoordinate q11EdgeS005G007082F02LogDown = q11EdgeS005G007082F02LogY := by
  have hBridge1 : q11EdgeS005G007082F02LogDown = N3.frac (1010311258595) (1099511627776) := by simp only [q11EdgeS005G007082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1010311258595 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-89200369181 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082F02LogDown - (1 : Rat)) = N3.frac (-89200369181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1010311258595 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2109822886371 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082F02LogDown + (1 : Rat)) = N3.frac (2109822886371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-89200369181 : Int) * 1099511627776 * (2109822886371 : Int) = (-89200369181 : Int) * 1099511627776 * (2109822886371 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082F02LogDown - (1 : Rat)) / (q11EdgeS005G007082F02LogDown + (1 : Rat))) = N3.frac (-89200369181) (2109822886371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082F02LogDown = ((q11EdgeS005G007082F02LogDown - (1 : Rat)) / (q11EdgeS005G007082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082F02LogDown = N3.frac (-89200369181) (2109822886371) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-89200369181 : Int) * 2109822886371 = (-89200369181 : Int) * 2109822886371 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082F02LogDown = q11EdgeS005G007082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082F02LogH0 : Rat := ((2914524463499042576014950583108406606250314735498956696364777579040694486778346870390428941894369908094199513598962477198132 : Rat) / 2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335)
def q11EdgeS005G007082F02LogH1 : Rat := ((218354229339305924658679595171067843954785822775074492422604830653452102808957564674000793500557277 : Rat) / 654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935)
def q11EdgeS005G007082F02LogH2 : Rat := ((29438091565854240307579512249198989784070693803482270903916888922968132512 : Rat) / 147002507859754189470895848253372197019081877664727668299832071106863969535)
def q11EdgeS005G007082F02LogH3 : Rat := ((6614042592163729209866467691014784545299050123527 : Rat) / 46233926841823145463379227536578465777944244867389)
def q11EdgeS005G007082F02LogH4 : Rat := ((165106023849029204055700 : Rat) / 1483784203951619192516547)
def q11EdgeS005G007082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082F02LogP1 : Rat := ((7956705862026694610761 : Rat) / 4451352611854857577549641)
def q11EdgeS005G007082F02LogP2 : Rat := ((63309168174809965375852426564207681296999121 : Rat) / 19814540075067062341448240372819342476261819228881)
def q11EdgeS005G007082F02LogP3 : Rat := ((503732429536544305844091276521208044756969529696137033172454141081 : Rat) / 88201504715852513682537508952023318211449126598836600979899242664118381721)
def q11EdgeS005G007082F02LogP4 : Rat := ((4008050774986370962666572827828897971217827089204925779035729929971223725105279874772641 : Rat) / 392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161)
def q11EdgeS005G007082F02LogP5 : Rat := ((31890881096634694164104288738564446244853543579628472340619036159886138809250756552026632471924564474866989801 : Rat) / 1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201)
def q11EdgeS005G007082F02LogP6 : Rat := ((253746360566789574185805780173195357147296811113922203100018078400281889696186339123037379541682853978514758929121936121985451848561 : Rat) / 7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841)
theorem q11EdgeS005G007082F02LogH6_exact : hsum (q11EdgeS005G007082F02LogY ^ 2) 6 0 = q11EdgeS005G007082F02LogH6 := by
  have hBridge1 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge8 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082F02LogH5_exact : hsum (q11EdgeS005G007082F02LogY ^ 2) 5 1 = q11EdgeS005G007082F02LogH5 := by
  have hBridge1 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge8 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7956705862026694610761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4451352611854857577549641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH6)) = q11EdgeS005G007082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 5 0 q11EdgeS005G007082F02LogH6 q11EdgeS005G007082F02LogH5 q11EdgeS005G007082F02LogH6_exact hBridge32
theorem q11EdgeS005G007082F02LogH4_exact : hsum (q11EdgeS005G007082F02LogY ^ 2) 4 2 = q11EdgeS005G007082F02LogH4 := by
  have hBridge1 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge8 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F02LogH4 = N3.frac (165106023849029204055700) (1483784203951619192516547) := by simp only [q11EdgeS005G007082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7956705862026694610761 : Int) * (1 : Int) * (4451352611854857577549641 : Int) = (723336896547881328251 : Int) * 4451352611854857577549641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH5) = N3.frac (723336896547881328251) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1483784203951619192516547 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4451352611854857577549641 + (723336896547881328251 : Int) * 9) * (1483784203951619192516547 : Int) = (165106023849029204055700 : Int) * 9 * 4451352611854857577549641 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH5)) = N3.frac (165106023849029204055700) (1483784203951619192516547) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1483784203951619192516547 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1483784203951619192516547 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (165106023849029204055700 : Int) * 1483784203951619192516547 = (165106023849029204055700 : Int) * 1483784203951619192516547 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH5)) = q11EdgeS005G007082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 4 1 q11EdgeS005G007082F02LogH5 q11EdgeS005G007082F02LogH4 q11EdgeS005G007082F02LogH5_exact hBridge32
theorem q11EdgeS005G007082F02LogH3_exact : hsum (q11EdgeS005G007082F02LogY ^ 2) 3 3 = q11EdgeS005G007082F02LogH3 := by
  have hBridge1 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge8 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F02LogH3 = N3.frac (6614042592163729209866467691014784545299050123527) (46233926841823145463379227536578465777944244867389) := by simp only [q11EdgeS005G007082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F02LogH4 = N3.frac (165106023849029204055700) (1483784203951619192516547) := by simp only [q11EdgeS005G007082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1483784203951619192516547 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6604846691689020780482746790939780825420606409627 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7956705862026694610761 : Int) * (165106023849029204055700 : Int) * (6604846691689020780482746790939780825420606409627 : Int) = (1313700067815489911960128582143388554063387700 : Int) * 4451352611854857577549641 * 1483784203951619192516547 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH4) = N3.frac (1313700067815489911960128582143388554063387700) (6604846691689020780482746790939780825420606409627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6604846691689020780482746790939780825420606409627 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46233926841823145463379227536578465777944244867389 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6604846691689020780482746790939780825420606409627 + (1313700067815489911960128582143388554063387700 : Int) * 7) * (46233926841823145463379227536578465777944244867389 : Int) = (6614042592163729209866467691014784545299050123527 : Int) * 7 * 6604846691689020780482746790939780825420606409627 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH4)) = N3.frac (6614042592163729209866467691014784545299050123527) (46233926841823145463379227536578465777944244867389) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46233926841823145463379227536578465777944244867389 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46233926841823145463379227536578465777944244867389 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6614042592163729209866467691014784545299050123527 : Int) * 46233926841823145463379227536578465777944244867389 = (6614042592163729209866467691014784545299050123527 : Int) * 46233926841823145463379227536578465777944244867389 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH4)) = q11EdgeS005G007082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 3 2 q11EdgeS005G007082F02LogH4 q11EdgeS005G007082F02LogH3 q11EdgeS005G007082F02LogH4_exact hBridge32
theorem q11EdgeS005G007082F02LogH2_exact : hsum (q11EdgeS005G007082F02LogY ^ 2) 2 4 = q11EdgeS005G007082F02LogH2 := by
  have hBridge1 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge8 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F02LogH2 = N3.frac (29438091565854240307579512249198989784070693803482270903916888922968132512) (147002507859754189470895848253372197019081877664727668299832071106863969535) := by simp only [q11EdgeS005G007082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F02LogH3 = N3.frac (6614042592163729209866467691014784545299050123527) (46233926841823145463379227536578465777944244867389) := by simp only [q11EdgeS005G007082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46233926841823145463379227536578465777944244867389 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29400501571950837894179169650674439403816375532945533659966414221372793907 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7956705862026694610761 : Int) * (6614042592163729209866467691014784545299050123527 : Int) * (29400501571950837894179169650674439403816375532945533659966414221372793907 : Int) = (7517998780680482680068519704910076050863654107347448790094940319067721 : Int) * 4451352611854857577549641 * 46233926841823145463379227536578465777944244867389 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH3) = N3.frac (7517998780680482680068519704910076050863654107347448790094940319067721) (29400501571950837894179169650674439403816375532945533659966414221372793907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29400501571950837894179169650674439403816375532945533659966414221372793907 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (147002507859754189470895848253372197019081877664727668299832071106863969535 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29400501571950837894179169650674439403816375532945533659966414221372793907 + (7517998780680482680068519704910076050863654107347448790094940319067721 : Int) * 5) * (147002507859754189470895848253372197019081877664727668299832071106863969535 : Int) = (29438091565854240307579512249198989784070693803482270903916888922968132512 : Int) * 5 * 29400501571950837894179169650674439403816375532945533659966414221372793907 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH3)) = N3.frac (29438091565854240307579512249198989784070693803482270903916888922968132512) (147002507859754189470895848253372197019081877664727668299832071106863969535) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147002507859754189470895848253372197019081877664727668299832071106863969535 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (147002507859754189470895848253372197019081877664727668299832071106863969535 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29438091565854240307579512249198989784070693803482270903916888922968132512 : Int) * 147002507859754189470895848253372197019081877664727668299832071106863969535 = (29438091565854240307579512249198989784070693803482270903916888922968132512 : Int) * 147002507859754189470895848253372197019081877664727668299832071106863969535 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH3)) = q11EdgeS005G007082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 2 3 q11EdgeS005G007082F02LogH3 q11EdgeS005G007082F02LogH2 q11EdgeS005G007082F02LogH3_exact hBridge32
theorem q11EdgeS005G007082F02LogH1_exact : hsum (q11EdgeS005G007082F02LogY ^ 2) 1 5 = q11EdgeS005G007082F02LogH1 := by
  have hBridge1 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge8 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F02LogH1 = N3.frac (218354229339305924658679595171067843954785822775074492422604830653452102808957564674000793500557277) (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935) := by simp only [q11EdgeS005G007082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F02LogH2 = N3.frac (29438091565854240307579512249198989784070693803482270903916888922968132512) (147002507859754189470895848253372197019081877664727668299832071106863969535) := by simp only [q11EdgeS005G007082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (147002507859754189470895848253372197019081877664727668299832071106863969535 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7956705862026694610761 : Int) * (29438091565854240307579512249198989784070693803482270903916888922968132512 : Int) * (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 : Int) = (234230235728911031288771744087774598816944002274894643523458722702327823377515892154214909161632 : Int) * 4451352611854857577549641 * 147002507859754189470895848253372197019081877664727668299832071106863969535 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH2) = N3.frac (234230235728911031288771744087774598816944002274894643523458722702327823377515892154214909161632) (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 + (234230235728911031288771744087774598816944002274894643523458722702327823377515892154214909161632 : Int) * 3) * (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 : Int) = (218354229339305924658679595171067843954785822775074492422604830653452102808957564674000793500557277 : Int) * 3 * 654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH2)) = N3.frac (218354229339305924658679595171067843954785822775074492422604830653452102808957564674000793500557277) (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (218354229339305924658679595171067843954785822775074492422604830653452102808957564674000793500557277 : Int) * 654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 = (218354229339305924658679595171067843954785822775074492422604830653452102808957564674000793500557277 : Int) * 654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH2)) = q11EdgeS005G007082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 1 4 q11EdgeS005G007082F02LogH2 q11EdgeS005G007082F02LogH1 q11EdgeS005G007082F02LogH2_exact hBridge32
theorem q11EdgeS005G007082F02LogH0_exact : hsum (q11EdgeS005G007082F02LogY ^ 2) 0 6 = q11EdgeS005G007082F02LogH0 := by
  have hBridge1 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge8 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F02LogH0 = N3.frac (2914524463499042576014950583108406606250314735498956696364777579040694486778346870390428941894369908094199513598962477198132) (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335) := by simp only [q11EdgeS005G007082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F02LogH1 = N3.frac (218354229339305924658679595171067843954785822775074492422604830653452102808957564674000793500557277) (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935) := by simp only [q11EdgeS005G007082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7956705862026694610761 : Int) * (218354229339305924658679595171067843954785822775074492422604830653452102808957564674000793500557277 : Int) * (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 : Int) = (1737380376582376718903277181934087050368050330332024815767716179797840716828271546116308309571674521211760289146101057797 : Int) * 4451352611854857577549641 * 654359997310731040882172470280940208067906636318398793337244115792249324956740146345539735774186935 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH1) = N3.frac (1737380376582376718903277181934087050368050330332024815767716179797840716828271546116308309571674521211760289146101057797) (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 + (1737380376582376718903277181934087050368050330332024815767716179797840716828271546116308309571674521211760289146101057797 : Int) * 1) * (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 : Int) = (2914524463499042576014950583108406606250314735498956696364777579040694486778346870390428941894369908094199513598962477198132 : Int) * 1 * 2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH1)) = N3.frac (2914524463499042576014950583108406606250314735498956696364777579040694486778346870390428941894369908094199513598962477198132) (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2914524463499042576014950583108406606250314735498956696364777579040694486778346870390428941894369908094199513598962477198132 : Int) * 2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 = (2914524463499042576014950583108406606250314735498956696364777579040694486778346870390428941894369908094199513598962477198132 : Int) * 2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082F02LogY ^ 2) * q11EdgeS005G007082F02LogH1)) = q11EdgeS005G007082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 0 5 q11EdgeS005G007082F02LogH1 q11EdgeS005G007082F02LogH0 q11EdgeS005G007082F02LogH1_exact hBridge32
theorem q11EdgeS005G007082F02LogP0_exact : (q11EdgeS005G007082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082F02LogP0 := by
  have hBridge1 : q11EdgeS005G007082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082F02LogP1_exact : (q11EdgeS005G007082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082F02LogP1 := by
  have hBridge1 : q11EdgeS005G007082F02LogP1 = N3.frac (7956705862026694610761) (4451352611854857577549641) := by simp only [q11EdgeS005G007082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge10 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7956705862026694610761 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 1 * 4451352611854857577549641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F02LogP0 * (q11EdgeS005G007082F02LogY ^ 2)) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7956705862026694610761 : Int) * 4451352611854857577549641 = (7956705862026694610761 : Int) * 4451352611854857577549641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F02LogP0 * (q11EdgeS005G007082F02LogY ^ 2)) = q11EdgeS005G007082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 0 q11EdgeS005G007082F02LogP0 q11EdgeS005G007082F02LogP1 q11EdgeS005G007082F02LogP0_exact hBridge19
theorem q11EdgeS005G007082F02LogP2_exact : (q11EdgeS005G007082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082F02LogP2 := by
  have hBridge1 : q11EdgeS005G007082F02LogP2 = N3.frac (63309168174809965375852426564207681296999121) (19814540075067062341448240372819342476261819228881) := by simp only [q11EdgeS005G007082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F02LogP1 = N3.frac (7956705862026694610761) (4451352611854857577549641) := by simp only [q11EdgeS005G007082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge10 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge9.trans hBridge8
  have hInt11 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19814540075067062341448240372819342476261819228881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7956705862026694610761 : Int) * (7956705862026694610761 : Int) * (19814540075067062341448240372819342476261819228881 : Int) = (63309168174809965375852426564207681296999121 : Int) * 4451352611854857577549641 * 4451352611854857577549641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F02LogP1 * (q11EdgeS005G007082F02LogY ^ 2)) = N3.frac (63309168174809965375852426564207681296999121) (19814540075067062341448240372819342476261819228881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19814540075067062341448240372819342476261819228881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19814540075067062341448240372819342476261819228881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (63309168174809965375852426564207681296999121 : Int) * 19814540075067062341448240372819342476261819228881 = (63309168174809965375852426564207681296999121 : Int) * 19814540075067062341448240372819342476261819228881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F02LogP1 * (q11EdgeS005G007082F02LogY ^ 2)) = q11EdgeS005G007082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 1 q11EdgeS005G007082F02LogP1 q11EdgeS005G007082F02LogP2 q11EdgeS005G007082F02LogP1_exact hBridge19
theorem q11EdgeS005G007082F02LogP3_exact : (q11EdgeS005G007082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082F02LogP3 := by
  have hBridge1 : q11EdgeS005G007082F02LogP3 = N3.frac (503732429536544305844091276521208044756969529696137033172454141081) (88201504715852513682537508952023318211449126598836600979899242664118381721) := by simp only [q11EdgeS005G007082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F02LogP2 = N3.frac (63309168174809965375852426564207681296999121) (19814540075067062341448240372819342476261819228881) := by simp only [q11EdgeS005G007082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge10 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge9.trans hBridge8
  have hInt11 : (19814540075067062341448240372819342476261819228881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (88201504715852513682537508952023318211449126598836600979899242664118381721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (63309168174809965375852426564207681296999121 : Int) * (7956705862026694610761 : Int) * (88201504715852513682537508952023318211449126598836600979899242664118381721 : Int) = (503732429536544305844091276521208044756969529696137033172454141081 : Int) * 19814540075067062341448240372819342476261819228881 * 4451352611854857577549641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F02LogP2 * (q11EdgeS005G007082F02LogY ^ 2)) = N3.frac (503732429536544305844091276521208044756969529696137033172454141081) (88201504715852513682537508952023318211449126598836600979899242664118381721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88201504715852513682537508952023318211449126598836600979899242664118381721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (88201504715852513682537508952023318211449126598836600979899242664118381721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (503732429536544305844091276521208044756969529696137033172454141081 : Int) * 88201504715852513682537508952023318211449126598836600979899242664118381721 = (503732429536544305844091276521208044756969529696137033172454141081 : Int) * 88201504715852513682537508952023318211449126598836600979899242664118381721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F02LogP2 * (q11EdgeS005G007082F02LogY ^ 2)) = q11EdgeS005G007082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 2 q11EdgeS005G007082F02LogP2 q11EdgeS005G007082F02LogP3 q11EdgeS005G007082F02LogP2_exact hBridge19
theorem q11EdgeS005G007082F02LogP4_exact : (q11EdgeS005G007082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082F02LogP4 := by
  have hBridge1 : q11EdgeS005G007082F02LogP4 = N3.frac (4008050774986370962666572827828897971217827089204925779035729929971223725105279874772641) (392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161) := by simp only [q11EdgeS005G007082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F02LogP3 = N3.frac (503732429536544305844091276521208044756969529696137033172454141081) (88201504715852513682537508952023318211449126598836600979899242664118381721) := by simp only [q11EdgeS005G007082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge10 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge9.trans hBridge8
  have hInt11 : (88201504715852513682537508952023318211449126598836600979899242664118381721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (503732429536544305844091276521208044756969529696137033172454141081 : Int) * (7956705862026694610761 : Int) * (392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161 : Int) = (4008050774986370962666572827828897971217827089204925779035729929971223725105279874772641 : Int) * 88201504715852513682537508952023318211449126598836600979899242664118381721 * 4451352611854857577549641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F02LogP3 * (q11EdgeS005G007082F02LogY ^ 2)) = N3.frac (4008050774986370962666572827828897971217827089204925779035729929971223725105279874772641) (392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4008050774986370962666572827828897971217827089204925779035729929971223725105279874772641 : Int) * 392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161 = (4008050774986370962666572827828897971217827089204925779035729929971223725105279874772641 : Int) * 392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F02LogP3 * (q11EdgeS005G007082F02LogY ^ 2)) = q11EdgeS005G007082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 3 q11EdgeS005G007082F02LogP3 q11EdgeS005G007082F02LogP4 q11EdgeS005G007082F02LogP3_exact hBridge19
theorem q11EdgeS005G007082F02LogP5_exact : (q11EdgeS005G007082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082F02LogP5 := by
  have hBridge1 : q11EdgeS005G007082F02LogP5 = N3.frac (31890881096634694164104288738564446244853543579628472340619036159886138809250756552026632471924564474866989801) (1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201) := by simp only [q11EdgeS005G007082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F02LogP4 = N3.frac (4008050774986370962666572827828897971217827089204925779035729929971223725105279874772641) (392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161) := by simp only [q11EdgeS005G007082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge10 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge9.trans hBridge8
  have hInt11 : (392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4008050774986370962666572827828897971217827089204925779035729929971223725105279874772641 : Int) * (7956705862026694610761 : Int) * (1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201 : Int) = (31890881096634694164104288738564446244853543579628472340619036159886138809250756552026632471924564474866989801 : Int) * 392615998386438624529303482168564124840743981791039276002346469475349594974044087807323841464512161 * 4451352611854857577549641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F02LogP4 * (q11EdgeS005G007082F02LogY ^ 2)) = N3.frac (31890881096634694164104288738564446244853543579628472340619036159886138809250756552026632471924564474866989801) (1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31890881096634694164104288738564446244853543579628472340619036159886138809250756552026632471924564474866989801 : Int) * 1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201 = (31890881096634694164104288738564446244853543579628472340619036159886138809250756552026632471924564474866989801 : Int) * 1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F02LogP4 * (q11EdgeS005G007082F02LogY ^ 2)) = q11EdgeS005G007082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 4 q11EdgeS005G007082F02LogP4 q11EdgeS005G007082F02LogP5 q11EdgeS005G007082F02LogP4_exact hBridge19
theorem q11EdgeS005G007082F02LogP6_exact : (q11EdgeS005G007082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082F02LogP6 := by
  have hBridge1 : q11EdgeS005G007082F02LogP6 = N3.frac (253746360566789574185805780173195357147296811113922203100018078400281889696186339123037379541682853978514758929121936121985451848561) (7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841) := by simp only [q11EdgeS005G007082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F02LogP5 = N3.frac (31890881096634694164104288738564446244853543579628472340619036159886138809250756552026632471924564474866989801) (1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201) := by simp only [q11EdgeS005G007082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge10 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge9.trans hBridge8
  have hInt11 : (1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31890881096634694164104288738564446244853543579628472340619036159886138809250756552026632471924564474866989801 : Int) * (7956705862026694610761 : Int) * (7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841 : Int) = (253746360566789574185805780173195357147296811113922203100018078400281889696186339123037379541682853978514758929121936121985451848561 : Int) * 1747672249873476119577628383555883511519968011101174802929405917716537987636911159306587580150878940143792651985889825684201 * 4451352611854857577549641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F02LogP5 * (q11EdgeS005G007082F02LogY ^ 2)) = N3.frac (253746360566789574185805780173195357147296811113922203100018078400281889696186339123037379541682853978514758929121936121985451848561) (7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (253746360566789574185805780173195357147296811113922203100018078400281889696186339123037379541682853978514758929121936121985451848561 : Int) * 7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841 = (253746360566789574185805780173195357147296811113922203100018078400281889696186339123037379541682853978514758929121936121985451848561 : Int) * 7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F02LogP5 * (q11EdgeS005G007082F02LogY ^ 2)) = q11EdgeS005G007082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02LogY ^ 2) 5 q11EdgeS005G007082F02LogP5 q11EdgeS005G007082F02LogP6 q11EdgeS005G007082F02LogP5_exact hBridge19
def q11EdgeS005G007082F02LogPositive : QI := ⟨((1477733224137 : Rat) / 549755813888), ((2955466448277 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082F02LogPositive_exact : logPos q11EdgeS005G007082F02LogArgument q11EdgeS005G007082F02LogK = q11EdgeS005G007082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082F02LogArgument q11EdgeS005G007082F02LogK q11EdgeS005G007082F02LogDown q11EdgeS005G007082F02LogUp q11EdgeS005G007082F02LogY q11EdgeS005G007082F02LogH0 q11EdgeS005G007082F02LogP6 q11EdgeS005G007082F02LogPositive
    q11EdgeS005G007082F02LogDown_exact q11EdgeS005G007082F02LogUp_exact q11EdgeS005G007082F02LogY_exact q11EdgeS005G007082F02LogH0_exact q11EdgeS005G007082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F02LogDown = N3.frac (1010311258595) (1099511627776) := by simp only [q11EdgeS005G007082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082F02LogUp = N3.frac (252577814649) (274877906944) := by simp only [q11EdgeS005G007082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082F02LogY = N3.frac (-89200369181) (2109822886371) := by simp only [q11EdgeS005G007082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082F02LogH0 = N3.frac (2914524463499042576014950583108406606250314735498956696364777579040694486778346870390428941894369908094199513598962477198132) (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335) := by simp only [q11EdgeS005G007082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082F02LogP6 = N3.frac (253746360566789574185805780173195357147296811113922203100018078400281889696186339123037379541682853978514758929121936121985451848561) (7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841) := by simp only [q11EdgeS005G007082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1010311258595 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2109822886371 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-89200369181 : Int) * 1 < (0 : Int) * 2109822886371 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G007082F02LogY) = N3.frac (89200369181) (2109822886371) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-89200369181) (2109822886371))
  have hInt18 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-89200369181 : Int) * (2914524463499042576014950583108406606250314735498956696364777579040694486778346870390428941894369908094199513598962477198132 : Int) * (6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285 : Int) = (-259976658131170556820570847788741091822187376503951303556070280695381356043259864155702219225924993307379636737698082944639668883569892 : Int) * 2109822886371 * 2912787083122460199296047305926472519199946685168624671549009862860896646061518598844312633584798233572987753309816376140335 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogH0) = N3.frac (-259976658131170556820570847788741091822187376503951303556070280695381356043259864155702219225924993307379636737698082944639668883569892) (6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-259976658131170556820570847788741091822187376503951303556070280695381356043259864155702219225924993307379636737698082944639668883569892 : Int) * (6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285 : Int) = (-519953316262341113641141695577482183644374753007902607112140561390762712086519728311404438451849986614759273475396165889279337767139784 : Int) * 1 * 6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogH0)) = N3.frac (-519953316262341113641141695577482183644374753007902607112140561390762712086519728311404438451849986614759273475396165889279337767139784) (6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16413378609597301420080642909383714027059836959277326235633755717764475160924712329239531993179216937123821551922148121054680601152385314590934384854585681129011 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (89200369181 : Int) * (253746360566789574185805780173195357147296811113922203100018078400281889696186339123037379541682853978514758929121936121985451848561 : Int) * (16413378609597301420080642909383714027059836959277326235633755717764475160924712329239531993179216937123821551922148121054680601152385314590934384854585681129011 : Int) = (22634269040892770425315663081412755977974022547545884365434475261079346455368141377543798037180927152901231138534892914246601755602740103598541 : Int) * 2109822886371 * 7779505434140553210405594997571392484630034649969942254430027611981707793873792843913797059876616689572489906193364880324339334402335903719866921841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) = N3.frac (22634269040892770425315663081412755977974022547545884365434475261079346455368141377543798037180927152901231138534892914246601755602740103598541) (16413378609597301420080642909383714027059836959277326235633755717764475160924712329239531993179216937123821551922148121054680601152385314590934384854585681129011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2109822886371 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-89200369181 : Int) * (-89200369181 : Int) * (4451352611854857577549641 : Int) = (7956705862026694610761 : Int) * 2109822886371 * 2109822886371 := by decide +kernel
  have hBridge37 : (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) = N3.frac (7956705862026694610761) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G007082F02LogY ^ 2) = (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogY) := pow_two q11EdgeS005G007082F02LogY
  have hBridge39 : (q11EdgeS005G007082F02LogY ^ 2) = N3.frac (7956705862026694610761) (4451352611854857577549641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4451352611854857577549641 - (7956705862026694610761 : Int) * 1) * (4451352611854857577549641 : Int) = (4443395905992830882938880 : Int) * 1 * 4451352611854857577549641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2)) = N3.frac (4443395905992830882938880) (4451352611854857577549641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16413378609597301420080642909383714027059836959277326235633755717764475160924712329239531993179216937123821551922148121054680601152385314590934384854585681129011 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4451352611854857577549641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (16384040015873937075430498465155665411688646373774949990252410375953907062630048999489571187382890861959348033495379744868818161438077283900826966268947443220480 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4443395905992830882938880 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (22634269040892770425315663081412755977974022547545884365434475261079346455368141377543798037180927152901231138534892914246601755602740103598541 : Int) * 4451352611854857577549641 * (16384040015873937075430498465155665411688646373774949990252410375953907062630048999489571187382890861959348033495379744868818161438077283900826966268947443220480 : Int) = (22634269040892770425315663081412755977974022547545884365434475261079346455368141377543798037180927152901231138534892914246601755602740103598541 : Int) * 16413378609597301420080642909383714027059836959277326235633755717764475160924712329239531993179216937123821551922148121054680601152385314590934384854585681129011 * (4443395905992830882938880 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) / ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2))) = N3.frac (22634269040892770425315663081412755977974022547545884365434475261079346455368141377543798037180927152901231138534892914246601755602740103598541) (16384040015873937075430498465155665411688646373774949990252410375953907062630048999489571187382890861959348033495379744868818161438077283900826966268947443220480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16384040015873937075430498465155665411688646373774949990252410375953907062630048999489571187382890861959348033495379744868818161438077283900826966268947443220480 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (22634269040892770425315663081412755977974022547545884365434475261079346455368141377543798037180927152901231138534892914246601755602740103598541 : Int) * (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 : Int) = (22634269040892770425315663081412755977974022547545884365434475261079346455368141377543798037180927152901231138534892914246601755602740103598541 : Int) * 1 * 16384040015873937075430498465155665411688646373774949990252410375953907062630048999489571187382890861959348033495379744868818161438077283900826966268947443220480 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) / ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2)))) = N3.frac (22634269040892770425315663081412755977974022547545884365434475261079346455368141377543798037180927152901231138534892914246601755602740103598541) (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G007082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G007082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G007082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G007082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((252577814649 : Int) * 1099511627776 - (1010311258595 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G007082F02LogUp - q11EdgeS005G007082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1010311258595 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1010311258595 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1010311258595 : Int) = (1 : Int) * 1099511627776 * (1010311258595 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082F02LogUp - q11EdgeS005G007082F02LogDown) / q11EdgeS005G007082F02LogDown) = N3.frac (1) (1010311258595) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-519953316262341113641141695577482183644374753007902607112140561390762712086519728311404438451849986614759273475396165889279337767139784 : Int) * 8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 - (22634269040892770425315663081412755977974022547545884365434475261079346455368141377543798037180927152901231138534892914246601755602740103598541 : Int) * 6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285) * (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 : Int) = (-693107531036244658675647288032967838585193582814181350982514921374310883219759777135167790540954913144458788452160053171305076593534583630012677705386610119117 : Int) * 6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285 * 8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) / ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2))))) = N3.frac (-693107531036244658675647288032967838585193582814181350982514921374310883219759777135167790540954913144458788452160053171305076593534583630012677705386610119117) (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G007082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-693107531036244658675647288032967838585193582814181350982514921374310883219759777135167790540954913144458788452160053171305076593534583630012677705386610119117 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240) * (781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000 : Int) = (2099990344556087254749930370420153113058673885843423013138301408047413274903830288964248313425881221432957244869529143541421724608861088871853735905454682378114801097755949507 : Int) * 8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) / ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2))))) + ((q11EdgeS005G007082F02LogK : Rat) * L2.lo)) = N3.frac (2099990344556087254749930370420153113058673885843423013138301408047413274903830288964248313425881221432957244869529143541421724608861088871853735905454682378114801097755949507) (781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1638404001587393707543049846515566541168864637377494999025241037595390706263004899948957118738289086195934803349537974486881816143807728390082696626894744322048 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-519953316262341113641141695577482183644374753007902607112140561390762712086519728311404438451849986614759273475396165889279337767139784 : Int) * 8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 + (22634269040892770425315663081412755977974022547545884365434475261079346455368141377543798037180927152901231138534892914246601755602740103598541 : Int) * 6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285) * (1638404001587393707543049846515566541168864637377494999025241037595390706263004899948957118738289086195934803349537974486881816143807728390082696626894744322048 : Int) = (-138621506207248922681421841249485397590773483997733879006893965256508430470161850995294975960934431611372542818061149473768559904749751027361833299981280584407 : Int) * 6145464851097594876937354429321148704756843230971781321375893832448323837462626359445207345447379521944623257986351295316405006254874285 * 8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) / ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2))))) = N3.frac (-138621506207248922681421841249485397590773483997733879006893965256508430470161850995294975960934431611372542818061149473768559904749751027361833299981280584407) (1638404001587393707543049846515566541168864637377494999025241037595390706263004899948957118738289086195934803349537974486881816143807728390082696626894744322048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1638404001587393707543049846515566541168864637377494999025241037595390706263004899948957118738289086195934803349537974486881816143807728390082696626894744322048 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1010311258595 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-138621506207248922681421841249485397590773483997733879006893965256508430470161850995294975960934431611372542818061149473768559904749751027361833299981280584407 : Int) * 1010311258595 + (1 : Int) * 1638404001587393707543049846515566541168864637377494999025241037595390706263004899948957118738289086195934803349537974486881816143807728390082696626894744322048) * (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 : Int) = (-693107531028136201332864594243371001189673092282634174152276589779756166896790596316557301615026936296053097848953369651259229718103587272748639755944889953843 : Int) * 1638404001587393707543049846515566541168864637377494999025241037595390706263004899948957118738289086195934803349537974486881816143807728390082696626894744322048 * 1010311258595 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) / ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2))))) + ((q11EdgeS005G007082F02LogUp - q11EdgeS005G007082F02LogDown) / q11EdgeS005G007082F02LogDown)) = N3.frac (-693107531028136201332864594243371001189673092282634174152276589779756166896790596316557301615026936296053097848953369651259229718103587272748639755944889953843) (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G007082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-693107531028136201332864594243371001189673092282634174152276589779756166896790596316557301615026936296053097848953369651259229718103587272748639755944889953843 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240) * (781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000 : Int) = (2099990344556860537504404130435769025643587281483019809903973674467978366638094090688731641582465777521155413908108365766989021871283817967980451972989880087491675442823726653 : Int) * 8192020007936968537715249232577832705844323186887474995126205187976953531315024499744785593691445430979674016747689872434409080719038641950413483134473721610240 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) / ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2))))) + ((q11EdgeS005G007082F02LogUp - q11EdgeS005G007082F02LogDown) / q11EdgeS005G007082F02LogDown)) + ((q11EdgeS005G007082F02LogK : Rat) * L2.hi)) = N3.frac (2099990344556860537504404130435769025643587281483019809903973674467978366638094090688731641582465777521155413908108365766989021871283817967980451972989880087491675442823726653) (781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2955466448274 : Int) * 781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000 ≤ (2099990344556087254749930370420153113058673885843423013138301408047413274903830288964248313425881221432957244869529143541421724608861088871853735905454682378114801097755949507 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2099990344556087254749930370420153113058673885843423013138301408047413274903830288964248313425881221432957244869529143541421724608861088871853735905454682378114801097755949507 : Int) * 1099511627776 < ((2955466448274 : Int)+1) * 781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) / ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2))))) + ((q11EdgeS005G007082F02LogK : Rat) * L2.lo))) = N3.frac (2955466448274) 1099511627776 := root129_rdn_cert (2955466448274 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2955466448277 : Int)-1) * 781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000 < (2099990344556860537504404130435769025643587281483019809903973674467978366638094090688731641582465777521155413908108365766989021871283817967980451972989880087491675442823726653 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2099990344556860537504404130435769025643587281483019809903973674467978366638094090688731641582465777521155413908108365766989021871283817967980451972989880087491675442823726653 : Int) * 1099511627776 ≤ (2955466448277 : Int) * 781251908105561116954350398309500952324325865448710917961712378308959344035627794241407927865166228387801553416031825297776134559539665408173893273780224000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) / ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2))))) + ((q11EdgeS005G007082F02LogUp - q11EdgeS005G007082F02LogDown) / q11EdgeS005G007082F02LogDown)) + ((q11EdgeS005G007082F02LogK : Rat) * L2.hi))) = N3.frac (2955466448277) 1099511627776 := root129_rup_cert (2955466448277 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G007082F02LogPositive.lo = N3.frac (1477733224137) (549755813888) := by simp only [q11EdgeS005G007082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G007082F02LogPositive.hi = N3.frac (2955466448277) (1099511627776) := by simp only [q11EdgeS005G007082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2955466448274 : Int) * 549755813888 = (1477733224137 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) / ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2))))) + ((q11EdgeS005G007082F02LogK : Rat) * L2.lo))) = q11EdgeS005G007082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2955466448277 : Int) * 1099511627776 = (2955466448277 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G007082F02LogY * q11EdgeS005G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082F02LogY) * q11EdgeS005G007082F02LogP6) / ((1 : Rat) - (q11EdgeS005G007082F02LogY ^ 2))))) + ((q11EdgeS005G007082F02LogUp - q11EdgeS005G007082F02LogDown) / q11EdgeS005G007082F02LogDown)) + ((q11EdgeS005G007082F02LogK : Rat) * L2.hi))) = q11EdgeS005G007082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G007082F02LogValue : QI := ⟨((1477733224137 : Rat) / 549755813888), ((2955466448277 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082F02LogValue_exact : logI q11EdgeS005G007082F02LogArgument = q11EdgeS005G007082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082F02LogArgument q11EdgeS005G007082F02LogK q11EdgeS005G007082F02LogPositive q11EdgeS005G007082F02LogValue q11EdgeS005G007082F02LogK_exact q11EdgeS005G007082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F02LogArgument = N3.frac (224097211453379653358028653813783269481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (224097211453379653358028653813783269481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082F02LogPositive.lo = N3.frac (1477733224137) (549755813888) := by simp only [q11EdgeS005G007082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082F02LogPositive.hi = N3.frac (2955466448277) (1099511627776) := by simp only [q11EdgeS005G007082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082F02LogValue.lo = N3.frac (1477733224137) (549755813888) := by simp only [q11EdgeS005G007082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082F02LogValue.hi = N3.frac (2955466448277) (1099511627776) := by simp only [q11EdgeS005G007082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1477733224137 : Int) * 549755813888 = (1477733224137 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082F02LogPositive.lo = q11EdgeS005G007082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2955466448277 : Int) * 1099511627776 = (2955466448277 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082F02LogPositive.hi = q11EdgeS005G007082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082F02AtanMagnitude : Rat := ((14287257362421912941 : Rat) / 4468947137000000000)
def q11EdgeS005G007082F02AtanReduced : Rat := ((4468947137000000000 : Rat) / 14287257362421912941)
def q11EdgeS005G007082F02AtanRatio : Rat := ((3588531185578087059 : Rat) / 61617976586687651764)
def q11EdgeS005G007082F02AtanDown : Rat := ((32016888445 : Rat) / 549755813888)
def q11EdgeS005G007082F02AtanUp : Rat := ((64033776891 : Rat) / 1099511627776)
def q11EdgeS005G007082F02AtanIndex : Nat := 1
theorem q11EdgeS005G007082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082F02AtanArgument = q11EdgeS005G007082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082F02AtanArgument = N3.frac (14287257362421912941) (4468947137000000000) := by simp only [q11EdgeS005G007082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4468947137000000000 ≤ (14287257362421912941 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082F02AtanMagnitude = N3.frac (14287257362421912941) (4468947137000000000) := by simp only [q11EdgeS005G007082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14287257362421912941 : Int) * 4468947137000000000 = (14287257362421912941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082F02AtanArgument = q11EdgeS005G007082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082F02AtanMagnitude = q11EdgeS005G007082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G007082F02AtanMagnitude = N3.frac (14287257362421912941) (4468947137000000000) := by simp only [q11EdgeS005G007082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4468947137000000000 < (14287257362421912941 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (14287257362421912941 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14287257362421912941 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4468947137000000000 * (14287257362421912941 : Int) = (4468947137000000000 : Int) * 1 * (14287257362421912941 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G007082F02AtanMagnitude) = N3.frac (4468947137000000000) (14287257362421912941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G007082F02AtanReduced = N3.frac (4468947137000000000) (14287257362421912941) := by simp only [q11EdgeS005G007082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (14287257362421912941 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (14287257362421912941 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4468947137000000000 : Int) * 14287257362421912941 = (4468947137000000000 : Int) * 14287257362421912941 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G007082F02AtanMagnitude) = q11EdgeS005G007082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G007082F02AtanIndex_exact : atIdx q11EdgeS005G007082F02AtanReduced = q11EdgeS005G007082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G007082F02AtanReduced = N3.frac (4468947137000000000) (14287257362421912941) := by simp only [q11EdgeS005G007082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (14287257362421912941 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 14287257362421912941 ≤ (4468947137000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14287257362421912941 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (4468947137000000000 : Int) * 8 < (3 : Int) * 14287257362421912941 := by decide +kernel
  have hBridge25 : q11EdgeS005G007082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G007082F02AtanIndex]
theorem q11EdgeS005G007082F02AtanRatio_exact : (q11EdgeS005G007082F02AtanReduced - (q11EdgeS005G007082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082F02AtanReduced * ((q11EdgeS005G007082F02AtanIndex : Rat) / 4)) = q11EdgeS005G007082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G007082F02AtanReduced = N3.frac (4468947137000000000) (14287257362421912941) := by simp only [q11EdgeS005G007082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G007082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G007082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14287257362421912941 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (57149029449687651764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4468947137000000000 : Int) * 4 - (1 : Int) * 14287257362421912941) * (57149029449687651764 : Int) = (3588531185578087059 : Int) * 14287257362421912941 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082F02AtanReduced - ((q11EdgeS005G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3588531185578087059) (57149029449687651764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14287257362421912941 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14287257362421912941 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4468947137000000000 : Int) * (1 : Int) * (14287257362421912941 : Int) = (1117236784250000000 : Int) * 14287257362421912941 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F02AtanReduced * ((q11EdgeS005G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1117236784250000000) (14287257362421912941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (14287257362421912941 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14287257362421912941 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 14287257362421912941 + (1117236784250000000 : Int) * 1) * (14287257362421912941 : Int) = (15404494146671912941 : Int) * 1 * 14287257362421912941 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082F02AtanReduced * ((q11EdgeS005G007082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15404494146671912941) (14287257362421912941) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57149029449687651764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (14287257362421912941 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61617976586687651764 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15404494146671912941 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3588531185578087059 : Int) * 14287257362421912941 * (61617976586687651764 : Int) = (3588531185578087059 : Int) * 57149029449687651764 * (15404494146671912941 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082F02AtanReduced - ((q11EdgeS005G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082F02AtanReduced * ((q11EdgeS005G007082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3588531185578087059) (61617976586687651764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082F02AtanRatio = N3.frac (3588531185578087059) (61617976586687651764) := by simp only [q11EdgeS005G007082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (61617976586687651764 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (61617976586687651764 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3588531185578087059 : Int) * 61617976586687651764 = (3588531185578087059 : Int) * 61617976586687651764 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082F02AtanReduced - ((q11EdgeS005G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082F02AtanReduced * ((q11EdgeS005G007082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082F02AtanDown_exact : rdn q11EdgeS005G007082F02AtanRatio = q11EdgeS005G007082F02AtanDown := by
  have hBridge1 : q11EdgeS005G007082F02AtanRatio = N3.frac (3588531185578087059) (61617976586687651764) := by simp only [q11EdgeS005G007082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (61617976586687651764 : Nat) := by decide +kernel
  have hInt3 : (64033776890 : Int) * 61617976586687651764 ≤ (3588531185578087059 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3588531185578087059 : Int) * 1099511627776 < ((64033776890 : Int)+1) * 61617976586687651764 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082F02AtanRatio) = N3.frac (64033776890) 1099511627776 := root129_rdn_cert (64033776890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64033776890 : Int) * 549755813888 = (32016888445 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082F02AtanRatio) = q11EdgeS005G007082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082F02AtanUp_exact : rup q11EdgeS005G007082F02AtanRatio = q11EdgeS005G007082F02AtanUp := by
  have hBridge1 : q11EdgeS005G007082F02AtanRatio = N3.frac (3588531185578087059) (61617976586687651764) := by simp only [q11EdgeS005G007082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (61617976586687651764 : Nat) := by decide +kernel
  have hInt3 : ((64033776891 : Int)-1) * 61617976586687651764 < (3588531185578087059 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3588531185578087059 : Int) * 1099511627776 ≤ (64033776891 : Int) * 61617976586687651764 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082F02AtanRatio) = N3.frac (64033776891) 1099511627776 := root129_rup_cert (64033776891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082F02AtanUp = N3.frac (64033776891) (1099511627776) := by simp only [q11EdgeS005G007082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64033776891 : Int) * 1099511627776 = (64033776891 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082F02AtanRatio) = q11EdgeS005G007082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082F02AtanH0 : Rat := ((1745586053964479197538288553959981369621959835071783574200275542843439451656828367618432292740300210094938483325193220457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS005G007082F02AtanH1 : Rat := ((1923481732427266212977447543702625605660005208556728024464935025295712588471938094065775576197791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS005G007082F02AtanH2 : Rat := ((19085413547052220860954141148233764869161938691486932616497821260111408637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G007082F02AtanH3 : Rat := ((9019252074853793784089742857169238279040553017839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G007082F02AtanH4 : Rat := ((3315320273628934059779759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G007082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082F02AtanP1 : Rat := ((1025081145699574518025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G007082F02AtanP2 : Rat := ((1050791355268752321389184783519911049900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G007082F02AtanP3 : Rat := ((1077146406350101268238007478086106392708890546940726458521265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G007082F02AtanP4 : Rat := ((1104162472307541256976101732292613672098282802665869603741311324187520178822375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G007082F02AtanP5 : Rat := ((1131856132151489113221642185796854936349135075816220247928961609154434986017804270861322341607105478515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G007082F02AtanP6 : Rat := ((1160244380712937481759794313265007782679515795934641085108957958395220019458132075495017479005288952796524994438530351806640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G007082F02AtanH6_exact : hsum (-q11EdgeS005G007082F02AtanDown ^ 2) 6 0 = q11EdgeS005G007082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge8 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (-1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082F02AtanH5_exact : hsum (-q11EdgeS005G007082F02AtanDown ^ 2) 5 1 = q11EdgeS005G007082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge8 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (-1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1025081145699574518025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH6)) = q11EdgeS005G007082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F02AtanDown ^ 2) 5 0 q11EdgeS005G007082F02AtanH6 q11EdgeS005G007082F02AtanH5 q11EdgeS005G007082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_74c4416c3b3d7725 : q11EdgeS005G007082F02AtanH4 = N3.frac (3315320273628934059779759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanH4_exact : hsum (-q11EdgeS005G007082F02AtanDown ^ 2) 4 2 = q11EdgeS005G007082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge8 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (-1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F02AtanH4 = N3.frac (3315320273628934059779759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_74c4416c3b3d7725
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1025081145699574518025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1025081145699574518025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH5) = N3.frac (-1025081145699574518025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1025081145699574518025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315320273628934059779759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH5)) = N3.frac (3315320273628934059779759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315320273628934059779759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315320273628934059779759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH5)) = q11EdgeS005G007082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F02AtanDown ^ 2) 4 1 q11EdgeS005G007082F02AtanH5 q11EdgeS005G007082F02AtanH4 q11EdgeS005G007082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ff45a57e63fe2553 : q11EdgeS005G007082F02AtanH3 = N3.frac (9019252074853793784089742857169238279040553017839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanH3_exact : hsum (-q11EdgeS005G007082F02AtanDown ^ 2) 3 3 = q11EdgeS005G007082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge8 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (-1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F02AtanH3 = N3.frac (9019252074853793784089742857169238279040553017839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ff45a57e63fe2553
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F02AtanH4 = N3.frac (3315320273628934059779759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_74c4416c3b3d7725
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1025081145699574518025 : Int) * (3315320273628934059779759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3398472304452574613651006466108986440075655975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH4) = N3.frac (-3398472304452574613651006466108986440075655975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3398472304452574613651006466108986440075655975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9019252074853793784089742857169238279040553017839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH4)) = N3.frac (9019252074853793784089742857169238279040553017839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9019252074853793784089742857169238279040553017839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9019252074853793784089742857169238279040553017839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH4)) = q11EdgeS005G007082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F02AtanDown ^ 2) 3 2 q11EdgeS005G007082F02AtanH4 q11EdgeS005G007082F02AtanH3 q11EdgeS005G007082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eb16c7974dc7e4cb : q11EdgeS005G007082F02AtanH2 = N3.frac (19085413547052220860954141148233764869161938691486932616497821260111408637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanH2_exact : hsum (-q11EdgeS005G007082F02AtanDown ^ 2) 2 4 = q11EdgeS005G007082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge8 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (-1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F02AtanH2 = N3.frac (19085413547052220860954141148233764869161938691486932616497821260111408637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb16c7974dc7e4cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F02AtanH3 = N3.frac (9019252074853793784089742857169238279040553017839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ff45a57e63fe2553
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1025081145699574518025 : Int) * (9019252074853793784089742857169238279040553017839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-9245465250244391563000420399629937006507075873875782882539177652047975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH3) = N3.frac (-9245465250244391563000420399629937006507075873875782882539177652047975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-9245465250244391563000420399629937006507075873875782882539177652047975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19085413547052220860954141148233764869161938691486932616497821260111408637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH3)) = N3.frac (19085413547052220860954141148233764869161938691486932616497821260111408637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19085413547052220860954141148233764869161938691486932616497821260111408637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19085413547052220860954141148233764869161938691486932616497821260111408637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH3)) = q11EdgeS005G007082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F02AtanDown ^ 2) 2 3 q11EdgeS005G007082F02AtanH3 q11EdgeS005G007082F02AtanH2 q11EdgeS005G007082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5d29ac0c49b9467 : q11EdgeS005G007082F02AtanH1 = N3.frac (1923481732427266212977447543702625605660005208556728024464935025295712588471938094065775576197791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanH1_exact : hsum (-q11EdgeS005G007082F02AtanDown ^ 2) 1 5 = q11EdgeS005G007082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge8 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (-1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F02AtanH1 = N3.frac (1923481732427266212977447543702625605660005208556728024464935025295712588471938094065775576197791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5d29ac0c49b9467
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F02AtanH2 = N3.frac (19085413547052220860954141148233764869161938691486932616497821260111408637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb16c7974dc7e4cb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1025081145699574518025 : Int) * (19085413547052220860954141148233764869161938691486932616497821260111408637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-3912819516992494183685323973806185251028950288532873416965800512618492212936777244006619436385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH2) = N3.frac (-3912819516992494183685323973806185251028950288532873416965800512618492212936777244006619436385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-3912819516992494183685323973806185251028950288532873416965800512618492212936777244006619436385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1923481732427266212977447543702625605660005208556728024464935025295712588471938094065775576197791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH2)) = N3.frac (1923481732427266212977447543702625605660005208556728024464935025295712588471938094065775576197791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1923481732427266212977447543702625605660005208556728024464935025295712588471938094065775576197791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1923481732427266212977447543702625605660005208556728024464935025295712588471938094065775576197791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH2)) = q11EdgeS005G007082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F02AtanDown ^ 2) 1 4 q11EdgeS005G007082F02AtanH2 q11EdgeS005G007082F02AtanH1 q11EdgeS005G007082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f5191c1825925c11 : q11EdgeS005G007082F02AtanH0 = N3.frac (1745586053964479197538288553959981369621959835071783574200275542843439451656828367618432292740300210094938483325193220457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanH0_exact : hsum (-q11EdgeS005G007082F02AtanDown ^ 2) 0 6 = q11EdgeS005G007082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge8 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (-1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F02AtanH0 = N3.frac (1745586053964479197538288553959981369621959835071783574200275542843439451656828367618432292740300210094938483325193220457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f5191c1825925c11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F02AtanH1 = N3.frac (1923481732427266212977447543702625605660005208556728024464935025295712588471938094065775576197791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5d29ac0c49b9467
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1025081145699574518025 : Int) * (1923481732427266212977447543702625605660005208556728024464935025295712588471938094065775576197791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1971724858008744484711432561588189860936761051899916416567166221666800352615917419013244196355568406117081300894682775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH1) = N3.frac (-1971724858008744484711432561588189860936761051899916416567166221666800352615917419013244196355568406117081300894682775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1971724858008744484711432561588189860936761051899916416567166221666800352615917419013244196355568406117081300894682775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1745586053964479197538288553959981369621959835071783574200275542843439451656828367618432292740300210094938483325193220457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH1)) = N3.frac (1745586053964479197538288553959981369621959835071783574200275542843439451656828367618432292740300210094938483325193220457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1745586053964479197538288553959981369621959835071783574200275542843439451656828367618432292740300210094938483325193220457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1745586053964479197538288553959981369621959835071783574200275542843439451656828367618432292740300210094938483325193220457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082F02AtanDown ^ 2)) * q11EdgeS005G007082F02AtanH1)) = q11EdgeS005G007082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F02AtanDown ^ 2) 0 5 q11EdgeS005G007082F02AtanH1 q11EdgeS005G007082F02AtanH0 q11EdgeS005G007082F02AtanH1_exact hBridge33
theorem q11EdgeS005G007082F02AtanP0_exact : (q11EdgeS005G007082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G007082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b03a36f5e02035f : q11EdgeS005G007082F02AtanP1 = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanP1_exact : (q11EdgeS005G007082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G007082F02AtanP1 = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5b03a36f5e02035f
  have hBridge2 : q11EdgeS005G007082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge10 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1025081145699574518025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F02AtanP0 * (q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1025081145699574518025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1025081145699574518025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F02AtanP0 * (q11EdgeS005G007082F02AtanDown ^ 2)) = q11EdgeS005G007082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02AtanDown ^ 2) 0 q11EdgeS005G007082F02AtanP0 q11EdgeS005G007082F02AtanP1 q11EdgeS005G007082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_82764c304e1bf368 : q11EdgeS005G007082F02AtanP2 = N3.frac (1050791355268752321389184783519911049900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanP2_exact : (q11EdgeS005G007082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G007082F02AtanP2 = N3.frac (1050791355268752321389184783519911049900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_82764c304e1bf368
  have hBridge2 : q11EdgeS005G007082F02AtanP1 = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5b03a36f5e02035f
  have hBridge3 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge10 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1025081145699574518025 : Int) * (1025081145699574518025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1050791355268752321389184783519911049900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F02AtanP1 * (q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (1050791355268752321389184783519911049900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1050791355268752321389184783519911049900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1050791355268752321389184783519911049900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F02AtanP1 * (q11EdgeS005G007082F02AtanDown ^ 2)) = q11EdgeS005G007082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02AtanDown ^ 2) 1 q11EdgeS005G007082F02AtanP1 q11EdgeS005G007082F02AtanP2 q11EdgeS005G007082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_555cc6a1213023e7 : q11EdgeS005G007082F02AtanP3 = N3.frac (1077146406350101268238007478086106392708890546940726458521265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanP3_exact : (q11EdgeS005G007082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G007082F02AtanP3 = N3.frac (1077146406350101268238007478086106392708890546940726458521265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_555cc6a1213023e7
  have hBridge2 : q11EdgeS005G007082F02AtanP2 = N3.frac (1050791355268752321389184783519911049900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_82764c304e1bf368
  have hBridge3 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge10 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1050791355268752321389184783519911049900625 : Int) * (1025081145699574518025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1077146406350101268238007478086106392708890546940726458521265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F02AtanP2 * (q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (1077146406350101268238007478086106392708890546940726458521265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1077146406350101268238007478086106392708890546940726458521265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1077146406350101268238007478086106392708890546940726458521265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F02AtanP2 * (q11EdgeS005G007082F02AtanDown ^ 2)) = q11EdgeS005G007082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02AtanDown ^ 2) 2 q11EdgeS005G007082F02AtanP2 q11EdgeS005G007082F02AtanP3 q11EdgeS005G007082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_58c0711a20f59c09 : q11EdgeS005G007082F02AtanP4 = N3.frac (1104162472307541256976101732292613672098282802665869603741311324187520178822375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanP4_exact : (q11EdgeS005G007082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G007082F02AtanP4 = N3.frac (1104162472307541256976101732292613672098282802665869603741311324187520178822375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_58c0711a20f59c09
  have hBridge2 : q11EdgeS005G007082F02AtanP3 = N3.frac (1077146406350101268238007478086106392708890546940726458521265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_555cc6a1213023e7
  have hBridge3 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge10 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1077146406350101268238007478086106392708890546940726458521265625 : Int) * (1025081145699574518025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1104162472307541256976101732292613672098282802665869603741311324187520178822375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F02AtanP3 * (q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (1104162472307541256976101732292613672098282802665869603741311324187520178822375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1104162472307541256976101732292613672098282802665869603741311324187520178822375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1104162472307541256976101732292613672098282802665869603741311324187520178822375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F02AtanP3 * (q11EdgeS005G007082F02AtanDown ^ 2)) = q11EdgeS005G007082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02AtanDown ^ 2) 3 q11EdgeS005G007082F02AtanP3 q11EdgeS005G007082F02AtanP4 q11EdgeS005G007082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_150156cf4f998644 : q11EdgeS005G007082F02AtanP5 = N3.frac (1131856132151489113221642185796854936349135075816220247928961609154434986017804270861322341607105478515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanP5_exact : (q11EdgeS005G007082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G007082F02AtanP5 = N3.frac (1131856132151489113221642185796854936349135075816220247928961609154434986017804270861322341607105478515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_150156cf4f998644
  have hBridge2 : q11EdgeS005G007082F02AtanP4 = N3.frac (1104162472307541256976101732292613672098282802665869603741311324187520178822375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_58c0711a20f59c09
  have hBridge3 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge10 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1104162472307541256976101732292613672098282802665869603741311324187520178822375390625 : Int) * (1025081145699574518025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1131856132151489113221642185796854936349135075816220247928961609154434986017804270861322341607105478515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F02AtanP4 * (q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (1131856132151489113221642185796854936349135075816220247928961609154434986017804270861322341607105478515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1131856132151489113221642185796854936349135075816220247928961609154434986017804270861322341607105478515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1131856132151489113221642185796854936349135075816220247928961609154434986017804270861322341607105478515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F02AtanP4 * (q11EdgeS005G007082F02AtanDown ^ 2)) = q11EdgeS005G007082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02AtanDown ^ 2) 4 q11EdgeS005G007082F02AtanP4 q11EdgeS005G007082F02AtanP5 q11EdgeS005G007082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2cad86c9fe0f8653 : q11EdgeS005G007082F02AtanP6 = N3.frac (1160244380712937481759794313265007782679515795934641085108957958395220019458132075495017479005288952796524994438530351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanP6_exact : (q11EdgeS005G007082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G007082F02AtanP6 = N3.frac (1160244380712937481759794313265007782679515795934641085108957958395220019458132075495017479005288952796524994438530351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2cad86c9fe0f8653
  have hBridge2 : q11EdgeS005G007082F02AtanP5 = N3.frac (1131856132151489113221642185796854936349135075816220247928961609154434986017804270861322341607105478515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_150156cf4f998644
  have hBridge3 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32016888445 : Int) * (32016888445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1025081145699574518025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F02AtanDown ^ 2) = (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanDown) := pow_two q11EdgeS005G007082F02AtanDown
  have hBridge10 : (q11EdgeS005G007082F02AtanDown ^ 2) = N3.frac (1025081145699574518025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1131856132151489113221642185796854936349135075816220247928961609154434986017804270861322341607105478515625 : Int) * (1025081145699574518025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1160244380712937481759794313265007782679515795934641085108957958395220019458132075495017479005288952796524994438530351806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F02AtanP5 * (q11EdgeS005G007082F02AtanDown ^ 2)) = N3.frac (1160244380712937481759794313265007782679515795934641085108957958395220019458132075495017479005288952796524994438530351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1160244380712937481759794313265007782679515795934641085108957958395220019458132075495017479005288952796524994438530351806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1160244380712937481759794313265007782679515795934641085108957958395220019458132075495017479005288952796524994438530351806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F02AtanP5 * (q11EdgeS005G007082F02AtanDown ^ 2)) = q11EdgeS005G007082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F02AtanDown ^ 2) 5 q11EdgeS005G007082F02AtanP5 q11EdgeS005G007082F02AtanP6 q11EdgeS005G007082F02AtanP5_exact hBridge19
def q11EdgeS005G007082F02AtanSeries : QI := ⟨((219585369406096227413356898206089523292911365527768809041026940843727507829511520248922068629827956534785311958477124342364024655108581417875564065242228655 : Rat) / (9009 * 2 ^ 507)), ((219585369409529363944815165998070614696050294630902520701839191763864317392344690570508290469522555347243031759401790194878711948356355459933001870701746257 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G007082F02AtanShifted : QI := ⟨((545649755328987226991107267227686682966953766116207692228068584338967516882911128666183090656502842872200237433280584285996084564316336149539733273068206305248659822439547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((545649755330624274062091011679464329500213076148902504476282400665821323406748048039214615123436038633443688145454173951298554703055875460026660115328719261648798580380549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G007082F02AtanPositive : QI := ⟨((2281666282079104355084999885276761068074180577895522124172128527883082137797439165413984353101647866577332291590611877612450128824743452592598312050029550287116450410359931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2281666282080741402164983256189273682291445266950043059699858862823461936352664931202780669246989788249508170361185147011569840826674272628098067952416369855460386990887813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G007082F02AtanValue : QI := ⟨((1393790408299 : Rat) / 1099511627776), ((1393790408301 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_acb0100113717337 : q11EdgeS005G007082F02AtanSeries.lo = N3.frac (219585369406096227413356898206089523292911365527768809041026940843727507829511520248922068629827956534785311958477124342364024655108581417875564065242228655) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7c8054284bd9b4d : q11EdgeS005G007082F02AtanSeries.hi = N3.frac (219585369409529363944815165998070614696050294630902520701839191763864317392344690570508290469522555347243031759401790194878711948356355459933001870701746257) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanSeries_exact : atser q11EdgeS005G007082F02AtanRatio = q11EdgeS005G007082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082F02AtanRatio q11EdgeS005G007082F02AtanDown q11EdgeS005G007082F02AtanUp q11EdgeS005G007082F02AtanH0 q11EdgeS005G007082F02AtanP6 q11EdgeS005G007082F02AtanSeries
    q11EdgeS005G007082F02AtanDown_exact q11EdgeS005G007082F02AtanUp_exact q11EdgeS005G007082F02AtanH0_exact q11EdgeS005G007082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F02AtanDown = N3.frac (32016888445) (549755813888) := by simp only [q11EdgeS005G007082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082F02AtanUp = N3.frac (64033776891) (1099511627776) := by simp only [q11EdgeS005G007082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082F02AtanH0 = N3.frac (1745586053964479197538288553959981369621959835071783574200275542843439451656828367618432292740300210094938483325193220457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f5191c1825925c11
  have hBridge7 : q11EdgeS005G007082F02AtanP6 = N3.frac (1160244380712937481759794313265007782679515795934641085108957958395220019458132075495017479005288952796524994438530351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2cad86c9fe0f8653
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (32016888445 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G007082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (32016888445 : Int) * (1745586053964479197538288553959981369621959835071783574200275542843439451656828367618432292740300210094938483325193220457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (55888233960928480460106503248357086505464599861763893262353602143480219023808644268550797042451775182419708279760203997442060919365 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanH0) = N3.frac (55888233960928480460106503248357086505464599861763893262353602143480219023808644268550797042451775182419708279760203997442060919365) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32016888445 : Int) * (1160244380712937481759794313265007782679515795934641085108957958395220019458132075495017479005288952796524994438530351806640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (37147414906224228921762556813951137900106860425054788133047257624134710584221744009200292778637465966677211530592671683539817100830078125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanP6) = N3.frac (37147414906224228921762556813951137900106860425054788133047257624134710584221744009200292778637465966677211530592671683539817100830078125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (37147414906224228921762556813951137900106860425054788133047257624134710584221744009200292778637465966677211530592671683539817100830078125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (37147414906224228921762556813951137900106860425054788133047257624134710584221744009200292778637465966677211530592671683539817100830078125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanP6) / (13 : Rat)) = N3.frac (37147414906224228921762556813951137900106860425054788133047257624134710584221744009200292778637465966677211530592671683539817100830078125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((55888233960928480460106503248357086505464599861763893262353602143480219023808644268550797042451775182419708279760203997442060919365 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (37147414906224228921762556813951137900106860425054788133047257624134710584221744009200292778637465966677211530592671683539817100830078125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (219585369406096227413356898206089523292911365527768809041026940843727507829511520248922068629827956534785311958477124342364024655108581417875564065242228655 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanH0) - ((q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanP6) / (13 : Rat))) = N3.frac (219585369406096227413356898206089523292911365527768809041026940843727507829511520248922068629827956534785311958477124342364024655108581417875564065242228655) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((55888233960928480460106503248357086505464599861763893262353602143480219023808644268550797042451775182419708279760203997442060919365 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (37147414906224228921762556813951137900106860425054788133047257624134710584221744009200292778637465966677211530592671683539817100830078125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (219585369406096278899673958232870808855815109664045938589135489969663860233010587299630938361165153286391103150004954156979206056551534804062065815730509905 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanH0) + ((q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanP6) / (13 : Rat))) = N3.frac (219585369406096278899673958232870808855815109664045938589135489969663860233010587299630938361165153286391103150004954156979206056551534804062065815730509905) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((64033776891 : Int) * 549755813888 - (32016888445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G007082F02AtanUp - q11EdgeS005G007082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((219585369406096278899673958232870808855815109664045938589135489969663860233010587299630938361165153286391103150004954156979206056551534804062065815730509905 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (219585369409529363944815165998070614696050294630902520701839191763864317392344690570508290469522555347243031759401790194878711948356355459933001870701746257 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanH0) + ((q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G007082F02AtanUp - q11EdgeS005G007082F02AtanDown)) = N3.frac (219585369409529363944815165998070614696050294630902520701839191763864317392344690570508290469522555347243031759401790194878711948356355459933001870701746257) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G007082F02AtanSeries.lo = N3.frac (219585369406096227413356898206089523292911365527768809041026940843727507829511520248922068629827956534785311958477124342364024655108581417875564065242228655) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acb0100113717337
  have hBridge52 : q11EdgeS005G007082F02AtanSeries.hi = N3.frac (219585369409529363944815165998070614696050294630902520701839191763864317392344690570508290469522555347243031759401790194878711948356355459933001870701746257) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7c8054284bd9b4d
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (219585369406096227413356898206089523292911365527768809041026940843727507829511520248922068629827956534785311958477124342364024655108581417875564065242228655 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (219585369406096227413356898206089523292911365527768809041026940843727507829511520248922068629827956534785311958477124342364024655108581417875564065242228655 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanH0) - ((q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanP6) / (13 : Rat))) = q11EdgeS005G007082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (219585369409529363944815165998070614696050294630902520701839191763864317392344690570508290469522555347243031759401790194878711948356355459933001870701746257 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (219585369409529363944815165998070614696050294630902520701839191763864317392344690570508290469522555347243031759401790194878711948356355459933001870701746257 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanH0) + ((q11EdgeS005G007082F02AtanDown * q11EdgeS005G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G007082F02AtanUp - q11EdgeS005G007082F02AtanDown)) = q11EdgeS005G007082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7ae73cf0dd4e8452 : q11EdgeS005G007082F02AtanShifted.lo = N3.frac (545649755328987226991107267227686682966953766116207692228068584338967516882911128666183090656502842872200237433280584285996084564316336149539733273068206305248659822439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_156f1dbf8175f926 : q11EdgeS005G007082F02AtanShifted.hi = N3.frac (545649755330624274062091011679464329500213076148902504476282400665821323406748048039214615123436038633443688145454173951298554703055875460026660115328719261648798580380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanShifted_exact : atanS q11EdgeS005G007082F02AtanReduced = q11EdgeS005G007082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082F02AtanReduced q11EdgeS005G007082F02AtanRatio q11EdgeS005G007082F02AtanIndex q11EdgeS005G007082F02AtanSeries q11EdgeS005G007082F02AtanShifted
    q11EdgeS005G007082F02AtanIndex_exact q11EdgeS005G007082F02AtanRatio_exact q11EdgeS005G007082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082F02AtanSeries.lo = N3.frac (219585369406096227413356898206089523292911365527768809041026940843727507829511520248922068629827956534785311958477124342364024655108581417875564065242228655) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acb0100113717337
  have hBridge9 : q11EdgeS005G007082F02AtanSeries.hi = N3.frac (219585369409529363944815165998070614696050294630902520701839191763864317392344690570508290469522555347243031759401790194878711948356355459933001870701746257) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7c8054284bd9b4d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (219585369406096227413356898206089523292911365527768809041026940843727507829511520248922068629827956534785311958477124342364024655108581417875564065242228655 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (545649755328987226991107267227686682966953766116207692228068584338967516882911128666183090656502842872200237433280584285996084564316336149539733273068206305248659822439547 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G007082F02AtanSeries.lo) = N3.frac (545649755328987226991107267227686682966953766116207692228068584338967516882911128666183090656502842872200237433280584285996084564316336149539733273068206305248659822439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (219585369409529363944815165998070614696050294630902520701839191763864317392344690570508290469522555347243031759401790194878711948356355459933001870701746257 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (545649755330624274062091011679464329500213076148902504476282400665821323406748048039214615123436038633443688145454173951298554703055875460026660115328719261648798580380549 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G007082F02AtanSeries.hi) = N3.frac (545649755330624274062091011679464329500213076148902504476282400665821323406748048039214615123436038633443688145454173951298554703055875460026660115328719261648798580380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082F02AtanShifted.lo = N3.frac (545649755328987226991107267227686682966953766116207692228068584338967516882911128666183090656502842872200237433280584285996084564316336149539733273068206305248659822439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ae73cf0dd4e8452
  have hBridge21 : q11EdgeS005G007082F02AtanShifted.hi = N3.frac (545649755330624274062091011679464329500213076148902504476282400665821323406748048039214615123436038633443688145454173951298554703055875460026660115328719261648798580380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_156f1dbf8175f926
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (545649755328987226991107267227686682966953766116207692228068584338967516882911128666183090656502842872200237433280584285996084564316336149539733273068206305248659822439547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (545649755328987226991107267227686682966953766116207692228068584338967516882911128666183090656502842872200237433280584285996084564316336149539733273068206305248659822439547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G007082F02AtanSeries.lo) = q11EdgeS005G007082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (545649755330624274062091011679464329500213076148902504476282400665821323406748048039214615123436038633443688145454173951298554703055875460026660115328719261648798580380549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (545649755330624274062091011679464329500213076148902504476282400665821323406748048039214615123436038633443688145454173951298554703055875460026660115328719261648798580380549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G007082F02AtanSeries.hi) = q11EdgeS005G007082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_305ca9b545919f0d : q11EdgeS005G007082F02AtanPositive.lo = N3.frac (2281666282079104355084999885276761068074180577895522124172128527883082137797439165413984353101647866577332291590611877612450128824743452592598312050029550287116450410359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f675beb468565a4e : q11EdgeS005G007082F02AtanPositive.hi = N3.frac (2281666282080741402164983256189273682291445266950043059699858862823461936352664931202780669246989788249508170361185147011569840826674272628098067952416369855460386990887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F02AtanPositive_exact : atanP q11EdgeS005G007082F02AtanMagnitude = q11EdgeS005G007082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082F02AtanMagnitude q11EdgeS005G007082F02AtanReduced q11EdgeS005G007082F02AtanShifted q11EdgeS005G007082F02AtanPositive
    q11EdgeS005G007082F02AtanReduced_exact q11EdgeS005G007082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F02AtanMagnitude = N3.frac (14287257362421912941) (4468947137000000000) := by simp only [q11EdgeS005G007082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4468947137000000000 < (14287257362421912941 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G007082F02AtanShifted.lo = N3.frac (545649755328987226991107267227686682966953766116207692228068584338967516882911128666183090656502842872200237433280584285996084564316336149539733273068206305248659822439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ae73cf0dd4e8452
  have hBridge24 : q11EdgeS005G007082F02AtanShifted.hi = N3.frac (545649755330624274062091011679464329500213076148902504476282400665821323406748048039214615123436038633443688145454173951298554703055875460026660115328719261648798580380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_156f1dbf8175f926
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (545649755330624274062091011679464329500213076148902504476282400665821323406748048039214615123436038633443688145454173951298554703055875460026660115328719261648798580380549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2281666282079104355084999885276761068074180577895522124172128527883082137797439165413984353101647866577332291590611877612450128824743452592598312050029550287116450410359931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082F02AtanShifted.hi) = N3.frac (2281666282079104355084999885276761068074180577895522124172128527883082137797439165413984353101647866577332291590611877612450128824743452592598312050029550287116450410359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (545649755328987226991107267227686682966953766116207692228068584338967516882911128666183090656502842872200237433280584285996084564316336149539733273068206305248659822439547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2281666282080741402164983256189273682291445266950043059699858862823461936352664931202780669246989788249508170361185147011569840826674272628098067952416369855460386990887813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082F02AtanShifted.lo) = N3.frac (2281666282080741402164983256189273682291445266950043059699858862823461936352664931202780669246989788249508170361185147011569840826674272628098067952416369855460386990887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G007082F02AtanPositive.lo = N3.frac (2281666282079104355084999885276761068074180577895522124172128527883082137797439165413984353101647866577332291590611877612450128824743452592598312050029550287116450410359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_305ca9b545919f0d
  have hBridge46 : q11EdgeS005G007082F02AtanPositive.hi = N3.frac (2281666282080741402164983256189273682291445266950043059699858862823461936352664931202780669246989788249508170361185147011569840826674272628098067952416369855460386990887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f675beb468565a4e
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2281666282079104355084999885276761068074180577895522124172128527883082137797439165413984353101647866577332291590611877612450128824743452592598312050029550287116450410359931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2281666282079104355084999885276761068074180577895522124172128527883082137797439165413984353101647866577332291590611877612450128824743452592598312050029550287116450410359931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082F02AtanShifted.hi) = q11EdgeS005G007082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2281666282080741402164983256189273682291445266950043059699858862823461936352664931202780669246989788249508170361185147011569840826674272628098067952416369855460386990887813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2281666282080741402164983256189273682291445266950043059699858862823461936352664931202780669246989788249508170361185147011569840826674272628098067952416369855460386990887813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082F02AtanShifted.lo) = q11EdgeS005G007082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G007082F02AtanValue_exact : atanI q11EdgeS005G007082F02AtanArgument = q11EdgeS005G007082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082F02AtanArgument q11EdgeS005G007082F02AtanMagnitude q11EdgeS005G007082F02AtanPositive q11EdgeS005G007082F02AtanValue
    q11EdgeS005G007082F02AtanMagnitude_exact q11EdgeS005G007082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F02AtanArgument = N3.frac (14287257362421912941) (4468947137000000000) := by simp only [q11EdgeS005G007082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4468947137000000000 ≤ (14287257362421912941 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082F02AtanPositive.lo = N3.frac (2281666282079104355084999885276761068074180577895522124172128527883082137797439165413984353101647866577332291590611877612450128824743452592598312050029550287116450410359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_305ca9b545919f0d
  have hBridge10 : q11EdgeS005G007082F02AtanPositive.hi = N3.frac (2281666282080741402164983256189273682291445266950043059699858862823461936352664931202780669246989788249508170361185147011569840826674272628098067952416369855460386990887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f675beb468565a4e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1393790408299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2281666282079104355084999885276761068074180577895522124172128527883082137797439165413984353101647866577332291590611877612450128824743452592598312050029550287116450410359931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1155027072393398992768498554939156386984731714222100130731903981977154128086934729320513622806458841759809583032782082407108751284194014623058464985232551962030907857043456 rfl
  have hInt13 : (2281666282079104355084999885276761068074180577895522124172128527883082137797439165413984353101647866577332291590611877612450128824743452592598312050029550287116450410359931 : Int) * 1099511627776 < ((1393790408299 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 644898219753594544032577249426068268918572008483098275545865301175804207594810452865971988873477105003638789605474062595457060741067307765701099532143448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G007082F02AtanPositive.lo) = N3.frac (1393790408299) 1099511627776 := root129_rdn_cert (1393790408299 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1393790408301 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2281666282080741402164983256189273682291445266950043059699858862823461936352664931202780669246989788249508170361185147011569840826674272628098067952416369855460386990887813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1155054079904869274995737694731750115664232225482031881524814919947450566020759735811234108992515209792618296094809902135822531433783410118294647665307942237953751030693887 rfl
  have hInt17 : (2281666282080741402164983256189273682291445266950043059699858862823461936352664931202780669246989788249508170361185147011569840826674272628098067952416369855460386990887813 : Int) * 1099511627776 ≤ (1393790408301 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 644871212242124261805338109633474540239071497223166524752954363205507769660985446375251502687420736970830076543446242866743280591477912270464916852068057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G007082F02AtanPositive.hi) = N3.frac (1393790408301) 1099511627776 := root129_rup_cert (1393790408301 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082F02AtanValue.lo = N3.frac (1393790408299) (1099511627776) := by simp only [q11EdgeS005G007082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082F02AtanValue.hi = N3.frac (1393790408301) (1099511627776) := by simp only [q11EdgeS005G007082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1393790408299 : Int) * 1099511627776 = (1393790408299 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082F02AtanPositive.lo) = q11EdgeS005G007082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1393790408301 : Int) * 1099511627776 = (1393790408301 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082F02AtanPositive.hi) = q11EdgeS005G007082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082F02 : EV := ⟨⟨((1489750174259 : Rat) / 549755813888), ((2979500348527 : Rat) / 1099511627776)⟩, ⟨((1477733224137 : Rat) / 1099511627776), ((2955466448277 : Rat) / 2199023255552)⟩, ⟨((1393790408299 : Rat) / 1099511627776), ((1393790408301 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082F02AtU_exact : edge q11EdgeS005G007082F02U q11EdgeS005G007082Y = q11EdgeS005G007082F02 := by
  refine q11Edge082_exact q11EdgeS005G007082F02U q11EdgeS005G007082Y q11EdgeS005G007082F02LogArgument q11EdgeS005G007082F02AtanArgument q11EdgeS005G007082F02LogValue q11EdgeS005G007082F02AtanValue q11EdgeS005G007082F02
    q11EdgeS005G007082F02LogArgument_exact q11EdgeS005G007082F02AtanArgument_exact q11EdgeS005G007082F02LogValue_exact q11EdgeS005G007082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F02U = N3.frac (14287257362421912941) (3904186467964045000) := by simp only [q11EdgeS005G007082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 3904186467964045000 ≤ (14287257362421912941 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082F02LogValue.lo = N3.frac (1477733224137) (549755813888) := by simp only [q11EdgeS005G007082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082F02LogValue.hi = N3.frac (2955466448277) (1099511627776) := by simp only [q11EdgeS005G007082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1477733224137 : Int) * (1099511627776 : Int) = (1477733224137 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.lo) = N3.frac (1477733224137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2955466448277 : Int) * (2199023255552 : Int) = (2955466448277 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.hi) = N3.frac (2955466448277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082F02AtanValue.lo = N3.frac (1393790408299) (1099511627776) := by simp only [q11EdgeS005G007082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082F02AtanValue.hi = N3.frac (1393790408301) (1099511627776) := by simp only [q11EdgeS005G007082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1477733224137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (378221596361 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.lo) - (1 : Rat)) = N3.frac (378221596361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (14287257362421912941 : Int) * (378221596361 : Int) * (4292698418532179194591313920000 : Int) = (5403749287235666245752384407701 : Int) * 3904186467964045000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.lo) - (1 : Rat))) = N3.frac (5403749287235666245752384407701) (4292698418532179194591313920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (1393790408299 : Int) * (13414682557913059983097856 : Int) = (19464923921080865906134375 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082F02AtanValue.lo) = N3.frac (19464923921080865906134375) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5403749287235666245752384407701 : Int) * 13414682557913059983097856 + (19464923921080865906134375 : Int) * 4292698418532179194591313920000) * (4292698418532179194591313920000 : Int) = (11632524941981543335715384407701 : Int) * 4292698418532179194591313920000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F02AtanValue.lo)) = N3.frac (11632524941981543335715384407701) (4292698418532179194591313920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2955466448277 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (756443192725 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.hi) - (1 : Rat)) = N3.frac (756443192725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (343415873482574335567305113600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (14287257362421912941 : Int) * (756443192725 : Int) * (343415873482574335567305113600 : Int) = (432299942980567770543681382169 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.hi) - (1 : Rat))) = N3.frac (432299942980567770543681382169) (343415873482574335567305113600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (1393790408301 : Int) * (13414682557913059983097856 : Int) = (19464923921108796825740625 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082F02AtanValue.hi) = N3.frac (19464923921108796825740625) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343415873482574335567305113600 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (343415873482574335567305113600 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((432299942980567770543681382169 : Int) * 13414682557913059983097856 + (19464923921108796825740625 : Int) * 343415873482574335567305113600) * (343415873482574335567305113600 : Int) = (930601995360952969282641382169 : Int) * 343415873482574335567305113600 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F02AtanValue.hi)) = N3.frac (930601995360952969282641382169) (343415873482574335567305113600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4292698418532179194591313920000 : Nat) := by decide +kernel
  have hInt79 : (2979500348518 : Int) * 4292698418532179194591313920000 ≤ (11632524941981543335715384407701 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (11632524941981543335715384407701 : Int) * 1099511627776 < ((2979500348518 : Int)+1) * 4292698418532179194591313920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F02AtanValue.lo))) = N3.frac (2979500348518) 1099511627776 := root129_rdn_cert (2979500348518 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343415873482574335567305113600 : Nat) := by decide +kernel
  have hInt83 : ((2979500348527 : Int)-1) * 343415873482574335567305113600 < (930601995360952969282641382169 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (930601995360952969282641382169 : Int) * 1099511627776 ≤ (2979500348527 : Int) * 343415873482574335567305113600 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F02AtanValue.hi))) = N3.frac (2979500348527) 1099511627776 := root129_rup_cert (2979500348527 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082F02.g.lo = N3.frac (1489750174259) (549755813888) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2979500348518 : Int) * 549755813888 = (1489750174259 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F02AtanValue.lo))) = q11EdgeS005G007082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082F02.g.hi = N3.frac (2979500348527) (1099511627776) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2979500348527 : Int) * 1099511627776 = (2979500348527 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F02AtanValue.hi))) = q11EdgeS005G007082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082F02.l.lo = N3.frac (1477733224137) (1099511627776) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1477733224137 : Int) * 1099511627776 = (1477733224137 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.lo) = q11EdgeS005G007082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082F02.l.hi = N3.frac (2955466448277) (2199023255552) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2955466448277 : Int) * 2199023255552 = (2955466448277 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F02LogValue.hi) = q11EdgeS005G007082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082F02.a.lo = N3.frac (1393790408299) (1099511627776) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1393790408299 : Int) * 1099511627776 = (1393790408299 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082F02AtanValue.lo = q11EdgeS005G007082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082F02.a.hi = N3.frac (1393790408301) (1099511627776) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1393790408301 : Int) * 1099511627776 = (1393790408301 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082F02AtanValue.hi = q11EdgeS005G007082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082F02_exact : edge (q11EdgeS005G007082X + frequencyEdge 2) q11EdgeS005G007082Y = q11EdgeS005G007082F02 := by
  rw [q11EdgeS005G007082F02U_exact]
  exact q11EdgeS005G007082F02AtU_exact

end Li2Lean.P0.Q11Data
end
