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

def q11EdgeS005G007082F00U : Rat := ((6478884426493822941 : Rat) / 3904186467964045000)
def q11EdgeS005G007082F00LogArgument : Rat := ((61947431925164689768536694829057889481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082F00AtanArgument : Rat := ((6478884426493822941 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082F00U_exact : q11EdgeS005G007082X + frequencyEdge 0 = q11EdgeS005G007082F00U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 2 + (1 : Int) * 3904186467964045000) * (3904186467964045000 : Int) = (6478884426493822941 : Int) * 3904186467964045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X + frequencyEdge 0) = N3.frac (6478884426493822941) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082F00U = N3.frac (6478884426493822941) (3904186467964045000) := by simp only [q11EdgeS005G007082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6478884426493822941 : Int) * 3904186467964045000 = (6478884426493822941 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X + frequencyEdge 0) = q11EdgeS005G007082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082F00LogArgument_exact : q11EdgeS005G007082F00U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082F00LogArgument := by
  have hBridge1 : q11EdgeS005G007082F00U = N3.frac (6478884426493822941) (3904186467964045000) := by simp only [q11EdgeS005G007082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6478884426493822941 : Int) * (6478884426493822941 : Int) * (15242671976633564975087412762025000000 : Int) = (41975943411864192999536694829057889481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F00U * q11EdgeS005G007082F00U) = N3.frac (41975943411864192999536694829057889481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00U ^ 2) = (q11EdgeS005G007082F00U * q11EdgeS005G007082F00U) := pow_two q11EdgeS005G007082F00U
  have hBridge8 : (q11EdgeS005G007082F00U ^ 2) = N3.frac (41975943411864192999536694829057889481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((41975943411864192999536694829057889481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (61947431925164689768536694829057889481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082F00U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (61947431925164689768536694829057889481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082F00LogArgument = N3.frac (61947431925164689768536694829057889481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61947431925164689768536694829057889481 : Int) * 15242671976633564975087412762025000000 = (61947431925164689768536694829057889481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082F00U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082F00AtanArgument_exact : q11EdgeS005G007082F00U / q11EdgeS005G007082Y = q11EdgeS005G007082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G007082F00U = N3.frac (6478884426493822941) (3904186467964045000) := by simp only [q11EdgeS005G007082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6478884426493822941 : Int) * 780837293592809 * (4468947137000000000 : Int) = (6478884426493822941 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F00U / q11EdgeS005G007082Y) = N3.frac (6478884426493822941) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082F00AtanArgument = N3.frac (6478884426493822941) (4468947137000000000) := by simp only [q11EdgeS005G007082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6478884426493822941 : Int) * 4468947137000000000 = (6478884426493822941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082F00U / q11EdgeS005G007082Y) = q11EdgeS005G007082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082F00LogK : Int := 2
def q11EdgeS005G007082F00LogDown : Rat := ((1117125688609 : Rat) / 1099511627776)
def q11EdgeS005G007082F00LogUp : Rat := ((558562844305 : Rat) / 549755813888)
def q11EdgeS005G007082F00LogY : Rat := ((17614060833 : Rat) / 2216637316385)
theorem q11EdgeS005G007082F00LogK_exact : logRed q11EdgeS005G007082F00LogArgument = q11EdgeS005G007082F00LogK := by
  have hBridge1 : q11EdgeS005G007082F00LogArgument = N3.frac (61947431925164689768536694829057889481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1980768408962360294718902225707251079 : Int) * 61947431925164689768536694829057889481 + (8050000443610700200815570321403288076 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082F00LogArgument.num = (61947431925164689768536694829057889481 : Int) ∧ q11EdgeS005G007082F00LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (-1980768408962360294718902225707251079) (8050000443610700200815570321403288076) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 61947431925164689768536694829057889481 := by decide +kernel
  have hInt6 : (61947431925164689768536694829057889481 : Nat) < 2 ^ (125 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 61947431925164689768536694829057889481 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 15242671976633564975087412762025000000 := by decide +kernel
  have hInt9 : (15242671976633564975087412762025000000 : Nat) < 2 ^ (123 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 15242671976633564975087412762025000000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (60970687906534259900349651048100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61947431925164689768536694829057889481 : Int) * 1 * (60970687906534259900349651048100000000 : Int) = (61947431925164689768536694829057889481 : Int) * 15242671976633564975087412762025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F00LogArgument / pow2z (2 : Int)) = N3.frac (61947431925164689768536694829057889481) (60970687906534259900349651048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (60970687906534259900349651048100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (61947431925164689768536694829057889481 : Int) * 3 ≤ (4 : Int) * 60970687906534259900349651048100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (60970687906534259900349651048100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 60970687906534259900349651048100000000 ≤ (61947431925164689768536694829057889481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 123 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 61947431925164689768536694829057889481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082F00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G007082F00LogDown_exact : rdn (q11EdgeS005G007082F00LogArgument / pow2z q11EdgeS005G007082F00LogK) = q11EdgeS005G007082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G007082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F00LogArgument = N3.frac (61947431925164689768536694829057889481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (60970687906534259900349651048100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61947431925164689768536694829057889481 : Int) * 1 * (60970687906534259900349651048100000000 : Int) = (61947431925164689768536694829057889481 : Int) * 15242671976633564975087412762025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F00LogArgument / pow2z q11EdgeS005G007082F00LogK) = N3.frac (61947431925164689768536694829057889481) (60970687906534259900349651048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (60970687906534259900349651048100000000 : Nat) := by decide +kernel
  have hInt17 : (1117125688609 : Int) * 60970687906534259900349651048100000000 ≤ (61947431925164689768536694829057889481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (61947431925164689768536694829057889481 : Int) * 1099511627776 < ((1117125688609 : Int)+1) * 60970687906534259900349651048100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082F00LogArgument / pow2z q11EdgeS005G007082F00LogK)) = N3.frac (1117125688609) 1099511627776 := root129_rdn_cert (1117125688609 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082F00LogDown = N3.frac (1117125688609) (1099511627776) := by simp only [q11EdgeS005G007082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1117125688609 : Int) * 1099511627776 = (1117125688609 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082F00LogArgument / pow2z q11EdgeS005G007082F00LogK)) = q11EdgeS005G007082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082F00LogUp_exact : rup (q11EdgeS005G007082F00LogArgument / pow2z q11EdgeS005G007082F00LogK) = q11EdgeS005G007082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G007082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F00LogArgument = N3.frac (61947431925164689768536694829057889481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (60970687906534259900349651048100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61947431925164689768536694829057889481 : Int) * 1 * (60970687906534259900349651048100000000 : Int) = (61947431925164689768536694829057889481 : Int) * 15242671976633564975087412762025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F00LogArgument / pow2z q11EdgeS005G007082F00LogK) = N3.frac (61947431925164689768536694829057889481) (60970687906534259900349651048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (60970687906534259900349651048100000000 : Nat) := by decide +kernel
  have hInt17 : ((1117125688610 : Int)-1) * 60970687906534259900349651048100000000 < (61947431925164689768536694829057889481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (61947431925164689768536694829057889481 : Int) * 1099511627776 ≤ (1117125688610 : Int) * 60970687906534259900349651048100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082F00LogArgument / pow2z q11EdgeS005G007082F00LogK)) = N3.frac (1117125688610) 1099511627776 := root129_rup_cert (1117125688610 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082F00LogUp = N3.frac (558562844305) (549755813888) := by simp only [q11EdgeS005G007082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1117125688610 : Int) * 549755813888 = (558562844305 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082F00LogArgument / pow2z q11EdgeS005G007082F00LogK)) = q11EdgeS005G007082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082F00LogY_exact : logCoordinate q11EdgeS005G007082F00LogDown = q11EdgeS005G007082F00LogY := by
  have hBridge1 : q11EdgeS005G007082F00LogDown = N3.frac (1117125688609) (1099511627776) := by simp only [q11EdgeS005G007082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1117125688609 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (17614060833 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082F00LogDown - (1 : Rat)) = N3.frac (17614060833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1117125688609 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2216637316385 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082F00LogDown + (1 : Rat)) = N3.frac (2216637316385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17614060833 : Int) * 1099511627776 * (2216637316385 : Int) = (17614060833 : Int) * 1099511627776 * (2216637316385 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082F00LogDown - (1 : Rat)) / (q11EdgeS005G007082F00LogDown + (1 : Rat))) = N3.frac (17614060833) (2216637316385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082F00LogDown = ((q11EdgeS005G007082F00LogDown - (1 : Rat)) / (q11EdgeS005G007082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082F00LogDown = N3.frac (17614060833) (2216637316385) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17614060833 : Int) * 2216637316385 = (17614060833 : Int) * 2216637316385 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082F00LogDown = q11EdgeS005G007082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082F00LogH0 : Rat := ((220519128825238821969592007555038784473762696868210837697030244279408243765531196311974750631711297441421077640667891984327068 : Rat) / 220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125)
def q11EdgeS005G007082F00LogH1 : Rat := ((44881183515002408217231918342150624398551151683909998465450775394151649031140936156165915848553236461 : Rat) / 134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375)
def q11EdgeS005G007082F00LogH2 : Rat := ((1826872128998617675036847081183128707469027768849186321692998040972331895008 : Rat) / 9133948659841796479298000453169123564615169803915826381525866113747119578125)
def q11EdgeS005G007082F00LogH3 : Rat := ((265578293131115841164780745998497702637666374219447 : Rat) / 1858956750618866325335710330402901533589797918098125)
def q11EdgeS005G007082F00LogH4 : Rat := ((54051083212546698106035476 : Rat) / 486434618246658964357354275)
def q11EdgeS005G007082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082F00LogP1 : Rat := ((310255139028624653889 : Rat) / 4913480992390494589468225)
def q11EdgeS005G007082F00LogP2 : Rat := ((96258251293671212943136541952265042824321 : Rat) / 24142295462582679549814419875362357579088284650625)
def q11EdgeS005G007082F00LogP3 : Rat := ((29864617137770251119213151886039422777752579646058951656434369 : Rat) / 118622709868075278951922083807391215124872335115789953006829430048663890625)
def q11EdgeS005G007082F00LogP4 : Rat := ((9265650942115555740152553276519364624146058753719101410006669012527908052469111041 : Rat) / 582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625)
def q11EdgeS005G007082F00LogP5 : Rat := ((2874715821236768751497622854516174965256117937909658078925383054798371635863416112187034054412133488449 : Rat) / 2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625)
def q11EdgeS005G007082F00LogP6 : Rat := ((891895356785600586318886338329842746210638750359177312931896044954285143858810459658812870437909883386303103879918804428161 : Rat) / 14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625)
theorem q11EdgeS005G007082F00LogH6_exact : hsum (q11EdgeS005G007082F00LogY ^ 2) 6 0 = q11EdgeS005G007082F00LogH6 := by
  have hBridge1 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge8 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082F00LogH5_exact : hsum (q11EdgeS005G007082F00LogY ^ 2) 5 1 = q11EdgeS005G007082F00LogH5 := by
  have hBridge1 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge8 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310255139028624653889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4913480992390494589468225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH6)) = q11EdgeS005G007082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 5 0 q11EdgeS005G007082F00LogH6 q11EdgeS005G007082F00LogH5 q11EdgeS005G007082F00LogH6_exact hBridge32
theorem q11EdgeS005G007082F00LogH4_exact : hsum (q11EdgeS005G007082F00LogY ^ 2) 4 2 = q11EdgeS005G007082F00LogH4 := by
  have hBridge1 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge8 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F00LogH4 = N3.frac (54051083212546698106035476) (486434618246658964357354275) := by simp only [q11EdgeS005G007082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54048290916295440484150475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310255139028624653889 : Int) * (1 : Int) * (54048290916295440484150475 : Int) = (310255139028624653889 : Int) * 4913480992390494589468225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH5) = N3.frac (310255139028624653889) (54048290916295440484150475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54048290916295440484150475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (486434618246658964357354275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54048290916295440484150475 + (310255139028624653889 : Int) * 9) * (486434618246658964357354275 : Int) = (54051083212546698106035476 : Int) * 9 * 54048290916295440484150475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH5)) = N3.frac (54051083212546698106035476) (486434618246658964357354275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (486434618246658964357354275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (486434618246658964357354275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54051083212546698106035476 : Int) * 486434618246658964357354275 = (54051083212546698106035476 : Int) * 486434618246658964357354275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH5)) = q11EdgeS005G007082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 4 1 q11EdgeS005G007082F00LogH5 q11EdgeS005G007082F00LogH4 q11EdgeS005G007082F00LogH5_exact hBridge32
theorem q11EdgeS005G007082F00LogH3_exact : hsum (q11EdgeS005G007082F00LogY ^ 2) 3 3 = q11EdgeS005G007082F00LogH3 := by
  have hBridge1 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge8 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F00LogH3 = N3.frac (265578293131115841164780745998497702637666374219447) (1858956750618866325335710330402901533589797918098125) := by simp only [q11EdgeS005G007082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F00LogH4 = N3.frac (54051083212546698106035476) (486434618246658964357354275) := by simp only [q11EdgeS005G007082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (486434618246658964357354275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (265565250088409475047958618628985933369971131156875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310255139028624653889 : Int) * (54051083212546698106035476 : Int) * (265565250088409475047958618628985933369971131156875 : Int) = (1863291815195159546018195644538466813606151796 : Int) * 4913480992390494589468225 * 486434618246658964357354275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH4) = N3.frac (1863291815195159546018195644538466813606151796) (265565250088409475047958618628985933369971131156875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (265565250088409475047958618628985933369971131156875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1858956750618866325335710330402901533589797918098125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 265565250088409475047958618628985933369971131156875 + (1863291815195159546018195644538466813606151796 : Int) * 7) * (1858956750618866325335710330402901533589797918098125 : Int) = (265578293131115841164780745998497702637666374219447 : Int) * 7 * 265565250088409475047958618628985933369971131156875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH4)) = N3.frac (265578293131115841164780745998497702637666374219447) (1858956750618866325335710330402901533589797918098125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1858956750618866325335710330402901533589797918098125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1858956750618866325335710330402901533589797918098125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (265578293131115841164780745998497702637666374219447 : Int) * 1858956750618866325335710330402901533589797918098125 = (265578293131115841164780745998497702637666374219447 : Int) * 1858956750618866325335710330402901533589797918098125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH4)) = q11EdgeS005G007082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 3 2 q11EdgeS005G007082F00LogH4 q11EdgeS005G007082F00LogH3 q11EdgeS005G007082F00LogH4_exact hBridge32
theorem q11EdgeS005G007082F00LogH2_exact : hsum (q11EdgeS005G007082F00LogY ^ 2) 2 4 = q11EdgeS005G007082F00LogH2 := by
  have hBridge1 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge8 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F00LogH2 = N3.frac (1826872128998617675036847081183128707469027768849186321692998040972331895008) (9133948659841796479298000453169123564615169803915826381525866113747119578125) := by simp only [q11EdgeS005G007082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F00LogH3 = N3.frac (265578293131115841164780745998497702637666374219447) (1858956750618866325335710330402901533589797918098125) := by simp only [q11EdgeS005G007082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1858956750618866325335710330402901533589797918098125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9133948659841796479298000453169123564615169803915826381525866113747119578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310255139028624653889 : Int) * (265578293131115841164780745998497702637666374219447 : Int) * (9133948659841796479298000453169123564615169803915826381525866113747119578125 : Int) = (82397030258379177246990549303994545993808066021045387824818222907979383 : Int) * 4913480992390494589468225 * 1858956750618866325335710330402901533589797918098125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH3) = N3.frac (82397030258379177246990549303994545993808066021045387824818222907979383) (9133948659841796479298000453169123564615169803915826381525866113747119578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9133948659841796479298000453169123564615169803915826381525866113747119578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9133948659841796479298000453169123564615169803915826381525866113747119578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9133948659841796479298000453169123564615169803915826381525866113747119578125 + (82397030258379177246990549303994545993808066021045387824818222907979383 : Int) * 5) * (9133948659841796479298000453169123564615169803915826381525866113747119578125 : Int) = (1826872128998617675036847081183128707469027768849186321692998040972331895008 : Int) * 5 * 9133948659841796479298000453169123564615169803915826381525866113747119578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH3)) = N3.frac (1826872128998617675036847081183128707469027768849186321692998040972331895008) (9133948659841796479298000453169123564615169803915826381525866113747119578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9133948659841796479298000453169123564615169803915826381525866113747119578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9133948659841796479298000453169123564615169803915826381525866113747119578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1826872128998617675036847081183128707469027768849186321692998040972331895008 : Int) * 9133948659841796479298000453169123564615169803915826381525866113747119578125 = (1826872128998617675036847081183128707469027768849186321692998040972331895008 : Int) * 9133948659841796479298000453169123564615169803915826381525866113747119578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH3)) = q11EdgeS005G007082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 2 3 q11EdgeS005G007082F00LogH3 q11EdgeS005G007082F00LogH2 q11EdgeS005G007082F00LogH3_exact hBridge32
theorem q11EdgeS005G007082F00LogH1_exact : hsum (q11EdgeS005G007082F00LogY ^ 2) 1 5 = q11EdgeS005G007082F00LogH1 := by
  have hBridge1 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge8 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F00LogH1 = N3.frac (44881183515002408217231918342150624398551151683909998465450775394151649031140936156165915848553236461) (134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375) := by simp only [q11EdgeS005G007082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F00LogH2 = N3.frac (1826872128998617675036847081183128707469027768849186321692998040972331895008) (9133948659841796479298000453169123564615169803915826381525866113747119578125) := by simp only [q11EdgeS005G007082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9133948659841796479298000453169123564615169803915826381525866113747119578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44879483125603298260312012962713419648037317542432508650386742201121170030314903870703020330092578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310255139028624653889 : Int) * (1826872128998617675036847081183128707469027768849186321692998040972331895008 : Int) * (44879483125603298260312012962713419648037317542432508650386742201121170030314903870703020330092578125 : Int) = (566796466369985639968459812401583504611380492496605021344397676826333608677428487631839486886112 : Int) * 4913480992390494589468225 * 9133948659841796479298000453169123564615169803915826381525866113747119578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH2) = N3.frac (566796466369985639968459812401583504611380492496605021344397676826333608677428487631839486886112) (44879483125603298260312012962713419648037317542432508650386742201121170030314903870703020330092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44879483125603298260312012962713419648037317542432508650386742201121170030314903870703020330092578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44879483125603298260312012962713419648037317542432508650386742201121170030314903870703020330092578125 + (566796466369985639968459812401583504611380492496605021344397676826333608677428487631839486886112 : Int) * 3) * (134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375 : Int) = (44881183515002408217231918342150624398551151683909998465450775394151649031140936156165915848553236461 : Int) * 3 * 44879483125603298260312012962713419648037317542432508650386742201121170030314903870703020330092578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH2)) = N3.frac (44881183515002408217231918342150624398551151683909998465450775394151649031140936156165915848553236461) (134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44881183515002408217231918342150624398551151683909998465450775394151649031140936156165915848553236461 : Int) * 134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375 = (44881183515002408217231918342150624398551151683909998465450775394151649031140936156165915848553236461 : Int) * 134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH2)) = q11EdgeS005G007082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 1 4 q11EdgeS005G007082F00LogH2 q11EdgeS005G007082F00LogH1 q11EdgeS005G007082F00LogH2_exact hBridge32
theorem q11EdgeS005G007082F00LogH0_exact : hsum (q11EdgeS005G007082F00LogY ^ 2) 0 6 = q11EdgeS005G007082F00LogH0 := by
  have hBridge1 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge8 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F00LogH0 = N3.frac (220519128825238821969592007555038784473762696868210837697030244279408243765531196311974750631711297441421077640667891984327068) (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125) := by simp only [q11EdgeS005G007082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F00LogH1 = N3.frac (44881183515002408217231918342150624398551151683909998465450775394151649031140936156165915848553236461) (134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375) := by simp only [q11EdgeS005G007082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310255139028624653889 : Int) * (44881183515002408217231918342150624398551151683909998465450775394151649031140936156165915848553236461 : Int) * (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 : Int) = (4641539277072096363672555798233448239965617089205115382467493417956783075753371661338797802968294240510319738028966748943 : Int) * 4913480992390494589468225 * 134638449376809894780936038888140258944111952627297525951160226603363510090944711612109060990277734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH1) = N3.frac (4641539277072096363672555798233448239965617089205115382467493417956783075753371661338797802968294240510319738028966748943) (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 + (4641539277072096363672555798233448239965617089205115382467493417956783075753371661338797802968294240510319738028966748943 : Int) * 1) * (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 : Int) = (220519128825238821969592007555038784473762696868210837697030244279408243765531196311974750631711297441421077640667891984327068 : Int) * 1 * 220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH1)) = N3.frac (220519128825238821969592007555038784473762696868210837697030244279408243765531196311974750631711297441421077640667891984327068) (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (220519128825238821969592007555038784473762696868210837697030244279408243765531196311974750631711297441421077640667891984327068 : Int) * 220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 = (220519128825238821969592007555038784473762696868210837697030244279408243765531196311974750631711297441421077640667891984327068 : Int) * 220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082F00LogY ^ 2) * q11EdgeS005G007082F00LogH1)) = q11EdgeS005G007082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 0 5 q11EdgeS005G007082F00LogH1 q11EdgeS005G007082F00LogH0 q11EdgeS005G007082F00LogH1_exact hBridge32
theorem q11EdgeS005G007082F00LogP0_exact : (q11EdgeS005G007082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082F00LogP0 := by
  have hBridge1 : q11EdgeS005G007082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082F00LogP1_exact : (q11EdgeS005G007082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082F00LogP1 := by
  have hBridge1 : q11EdgeS005G007082F00LogP1 = N3.frac (310255139028624653889) (4913480992390494589468225) := by simp only [q11EdgeS005G007082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge10 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (310255139028624653889 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 1 * 4913480992390494589468225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F00LogP0 * (q11EdgeS005G007082F00LogY ^ 2)) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (310255139028624653889 : Int) * 4913480992390494589468225 = (310255139028624653889 : Int) * 4913480992390494589468225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F00LogP0 * (q11EdgeS005G007082F00LogY ^ 2)) = q11EdgeS005G007082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 0 q11EdgeS005G007082F00LogP0 q11EdgeS005G007082F00LogP1 q11EdgeS005G007082F00LogP0_exact hBridge19
theorem q11EdgeS005G007082F00LogP2_exact : (q11EdgeS005G007082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082F00LogP2 := by
  have hBridge1 : q11EdgeS005G007082F00LogP2 = N3.frac (96258251293671212943136541952265042824321) (24142295462582679549814419875362357579088284650625) := by simp only [q11EdgeS005G007082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F00LogP1 = N3.frac (310255139028624653889) (4913480992390494589468225) := by simp only [q11EdgeS005G007082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge10 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge9.trans hBridge8
  have hInt11 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24142295462582679549814419875362357579088284650625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (310255139028624653889 : Int) * (310255139028624653889 : Int) * (24142295462582679549814419875362357579088284650625 : Int) = (96258251293671212943136541952265042824321 : Int) * 4913480992390494589468225 * 4913480992390494589468225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F00LogP1 * (q11EdgeS005G007082F00LogY ^ 2)) = N3.frac (96258251293671212943136541952265042824321) (24142295462582679549814419875362357579088284650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24142295462582679549814419875362357579088284650625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24142295462582679549814419875362357579088284650625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (96258251293671212943136541952265042824321 : Int) * 24142295462582679549814419875362357579088284650625 = (96258251293671212943136541952265042824321 : Int) * 24142295462582679549814419875362357579088284650625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F00LogP1 * (q11EdgeS005G007082F00LogY ^ 2)) = q11EdgeS005G007082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 1 q11EdgeS005G007082F00LogP1 q11EdgeS005G007082F00LogP2 q11EdgeS005G007082F00LogP1_exact hBridge19
theorem q11EdgeS005G007082F00LogP3_exact : (q11EdgeS005G007082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082F00LogP3 := by
  have hBridge1 : q11EdgeS005G007082F00LogP3 = N3.frac (29864617137770251119213151886039422777752579646058951656434369) (118622709868075278951922083807391215124872335115789953006829430048663890625) := by simp only [q11EdgeS005G007082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F00LogP2 = N3.frac (96258251293671212943136541952265042824321) (24142295462582679549814419875362357579088284650625) := by simp only [q11EdgeS005G007082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge10 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge9.trans hBridge8
  have hInt11 : (24142295462582679549814419875362357579088284650625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (118622709868075278951922083807391215124872335115789953006829430048663890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (96258251293671212943136541952265042824321 : Int) * (310255139028624653889 : Int) * (118622709868075278951922083807391215124872335115789953006829430048663890625 : Int) = (29864617137770251119213151886039422777752579646058951656434369 : Int) * 24142295462582679549814419875362357579088284650625 * 4913480992390494589468225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F00LogP2 * (q11EdgeS005G007082F00LogY ^ 2)) = N3.frac (29864617137770251119213151886039422777752579646058951656434369) (118622709868075278951922083807391215124872335115789953006829430048663890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118622709868075278951922083807391215124872335115789953006829430048663890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (118622709868075278951922083807391215124872335115789953006829430048663890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29864617137770251119213151886039422777752579646058951656434369 : Int) * 118622709868075278951922083807391215124872335115789953006829430048663890625 = (29864617137770251119213151886039422777752579646058951656434369 : Int) * 118622709868075278951922083807391215124872335115789953006829430048663890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F00LogP2 * (q11EdgeS005G007082F00LogY ^ 2)) = q11EdgeS005G007082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 2 q11EdgeS005G007082F00LogP2 q11EdgeS005G007082F00LogP3 q11EdgeS005G007082F00LogP2_exact hBridge19
theorem q11EdgeS005G007082F00LogP4_exact : (q11EdgeS005G007082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082F00LogP4 := by
  have hBridge1 : q11EdgeS005G007082F00LogP4 = N3.frac (9265650942115555740152553276519364624146058753719101410006669012527908052469111041) (582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625) := by simp only [q11EdgeS005G007082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F00LogP3 = N3.frac (29864617137770251119213151886039422777752579646058951656434369) (118622709868075278951922083807391215124872335115789953006829430048663890625) := by simp only [q11EdgeS005G007082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge10 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge9.trans hBridge8
  have hInt11 : (118622709868075278951922083807391215124872335115789953006829430048663890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29864617137770251119213151886039422777752579646058951656434369 : Int) * (310255139028624653889 : Int) * (582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625 : Int) = (9265650942115555740152553276519364624146058753719101410006669012527908052469111041 : Int) * 118622709868075278951922083807391215124872335115789953006829430048663890625 * 4913480992390494589468225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F00LogP3 * (q11EdgeS005G007082F00LogY ^ 2)) = N3.frac (9265650942115555740152553276519364624146058753719101410006669012527908052469111041) (582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9265650942115555740152553276519364624146058753719101410006669012527908052469111041 : Int) * 582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625 = (9265650942115555740152553276519364624146058753719101410006669012527908052469111041 : Int) * 582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F00LogP3 * (q11EdgeS005G007082F00LogY ^ 2)) = q11EdgeS005G007082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 3 q11EdgeS005G007082F00LogP3 q11EdgeS005G007082F00LogP4 q11EdgeS005G007082F00LogP3_exact hBridge19
theorem q11EdgeS005G007082F00LogP5_exact : (q11EdgeS005G007082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082F00LogP5 := by
  have hBridge1 : q11EdgeS005G007082F00LogP5 = N3.frac (2874715821236768751497622854516174965256117937909658078925383054798371635863416112187034054412133488449) (2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625) := by simp only [q11EdgeS005G007082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F00LogP4 = N3.frac (9265650942115555740152553276519364624146058753719101410006669012527908052469111041) (582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625) := by simp only [q11EdgeS005G007082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge10 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge9.trans hBridge8
  have hInt11 : (582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9265650942115555740152553276519364624146058753719101410006669012527908052469111041 : Int) * (310255139028624653889 : Int) * (2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625 : Int) = (2874715821236768751497622854516174965256117937909658078925383054798371635863416112187034054412133488449 : Int) * 582850430202640237146909259256018436987497630421201411043983664949625584809284465853285978312890625 * 4913480992390494589468225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F00LogP4 * (q11EdgeS005G007082F00LogY ^ 2)) = N3.frac (2874715821236768751497622854516174965256117937909658078925383054798371635863416112187034054412133488449) (2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2874715821236768751497622854516174965256117937909658078925383054798371635863416112187034054412133488449 : Int) * 2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625 = (2874715821236768751497622854516174965256117937909658078925383054798371635863416112187034054412133488449 : Int) * 2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F00LogP4 * (q11EdgeS005G007082F00LogY ^ 2)) = q11EdgeS005G007082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 4 q11EdgeS005G007082F00LogP4 q11EdgeS005G007082F00LogP5 q11EdgeS005G007082F00LogP4_exact hBridge19
theorem q11EdgeS005G007082F00LogP6_exact : (q11EdgeS005G007082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082F00LogP6 := by
  have hBridge1 : q11EdgeS005G007082F00LogP6 = N3.frac (891895356785600586318886338329842746210638750359177312931896044954285143858810459658812870437909883386303103879918804428161) (14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625) := by simp only [q11EdgeS005G007082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F00LogP5 = N3.frac (2874715821236768751497622854516174965256117937909658078925383054798371635863416112187034054412133488449) (2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625) := by simp only [q11EdgeS005G007082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge10 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge9.trans hBridge8
  have hInt11 : (2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2874715821236768751497622854516174965256117937909658078925383054798371635863416112187034054412133488449 : Int) * (310255139028624653889 : Int) * (14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625 : Int) = (891895356785600586318886338329842746210638750359177312931896044954285143858810459658812870437909883386303103879918804428161 : Int) * 2863824510207295452899069285704422740591204301962618604956464633584289441330590168056018335505302975937409965206881337890625 * 4913480992390494589468225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F00LogP5 * (q11EdgeS005G007082F00LogY ^ 2)) = N3.frac (891895356785600586318886338329842746210638750359177312931896044954285143858810459658812870437909883386303103879918804428161) (14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (891895356785600586318886338329842746210638750359177312931896044954285143858810459658812870437909883386303103879918804428161 : Int) * 14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625 = (891895356785600586318886338329842746210638750359177312931896044954285143858810459658812870437909883386303103879918804428161 : Int) * 14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F00LogP5 * (q11EdgeS005G007082F00LogY ^ 2)) = q11EdgeS005G007082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00LogY ^ 2) 5 q11EdgeS005G007082F00LogP5 q11EdgeS005G007082F00LogP6 q11EdgeS005G007082F00LogP5_exact hBridge19
def q11EdgeS005G007082F00LogPositive : QI := ⟨((1541721231633 : Rat) / 1099511627776), ((1541721231635 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082F00LogPositive_exact : logPos q11EdgeS005G007082F00LogArgument q11EdgeS005G007082F00LogK = q11EdgeS005G007082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082F00LogArgument q11EdgeS005G007082F00LogK q11EdgeS005G007082F00LogDown q11EdgeS005G007082F00LogUp q11EdgeS005G007082F00LogY q11EdgeS005G007082F00LogH0 q11EdgeS005G007082F00LogP6 q11EdgeS005G007082F00LogPositive
    q11EdgeS005G007082F00LogDown_exact q11EdgeS005G007082F00LogUp_exact q11EdgeS005G007082F00LogY_exact q11EdgeS005G007082F00LogH0_exact q11EdgeS005G007082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F00LogDown = N3.frac (1117125688609) (1099511627776) := by simp only [q11EdgeS005G007082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082F00LogUp = N3.frac (558562844305) (549755813888) := by simp only [q11EdgeS005G007082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082F00LogY = N3.frac (17614060833) (2216637316385) := by simp only [q11EdgeS005G007082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082F00LogH0 = N3.frac (220519128825238821969592007555038784473762696868210837697030244279408243765531196311974750631711297441421077640667891984327068) (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125) := by simp only [q11EdgeS005G007082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082F00LogP6 = N3.frac (891895356785600586318886338329842746210638750359177312931896044954285143858810459658812870437909883386303103879918804428161) (14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625) := by simp only [q11EdgeS005G007082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1117125688609 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2216637316385 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2216637316385 ≤ (17614060833 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G007082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17614060833 : Int) * (220519128825238821969592007555038784473762696868210837697030244279408243765531196311974750631711297441421077640667891984327068 : Int) * (488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125 : Int) = (3884237349967920435925650497265048745395232035042804279065380346178347054927759480398388503986967972026548115531140364161810058320527644 : Int) * 2216637316385 * 220514487285961749873228334999240551025522731251121632581647776785990286982455442940313411833908329147180567320929863017578125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogH0) = N3.frac (3884237349967920435925650497265048745395232035042804279065380346178347054927759480398388503986967972026548115531140364161810058320527644) (488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3884237349967920435925650497265048745395232035042804279065380346178347054927759480398388503986967972026548115531140364161810058320527644 : Int) * (488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125 : Int) = (7768474699935840871851300994530097490790464070085608558130760692356694109855518960796777007973935944053096231062280728323620116641055288 : Int) * 1 * 488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogH0)) = N3.frac (7768474699935840871851300994530097490790464070085608558130760692356694109855518960796777007973935944053096231062280728323620116641055288) (488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (31191073509114420397659890211310545134463763867934629692664949373124076482773546363322871278122789532408511851811045881888507199011576235524147650809957275390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17614060833 : Int) * (891895356785600586318886338329842746210638750359177312931896044954285143858810459658812870437909883386303103879918804428161 : Int) * (31191073509114420397659890211310545134463763867934629692664949373124076482773546363322871278122789532408511851811045881888507199011576235524147650809957275390625 : Int) = (15709899071091808065861331500154469751077971180613649789815894521856881227957243799447022324456692035338278910717608148298257632318113 : Int) * 2216637316385 * 14071347296445564163970046603772900298864768029950324088622387244429326116094427334194764027178276277807133823806519081321374521470361750761962890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) = N3.frac (15709899071091808065861331500154469751077971180613649789815894521856881227957243799447022324456692035338278910717608148298257632318113) (31191073509114420397659890211310545134463763867934629692664949373124076482773546363322871278122789532408511851811045881888507199011576235524147650809957275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2216637316385 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (17614060833 : Int) * (17614060833 : Int) * (4913480992390494589468225 : Int) = (310255139028624653889 : Int) * 2216637316385 * 2216637316385 := by decide +kernel
  have hBridge36 : (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) = N3.frac (310255139028624653889) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G007082F00LogY ^ 2) = (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogY) := pow_two q11EdgeS005G007082F00LogY
  have hBridge38 : (q11EdgeS005G007082F00LogY ^ 2) = N3.frac (310255139028624653889) (4913480992390494589468225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4913480992390494589468225 - (310255139028624653889 : Int) * 1) * (4913480992390494589468225 : Int) = (4913170737251465964814336 : Int) * 1 * 4913480992390494589468225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2)) = N3.frac (4913170737251465964814336) (4913480992390494589468225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (31191073509114420397659890211310545134463763867934629692664949373124076482773546363322871278122789532408511851811045881888507199011576235524147650809957275390625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4913480992390494589468225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (31189103990790647616958815838896118366798854935313846472236351911210319536930125625546491750847294877721357781175119519855968253569358907913046432153600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4913170737251465964814336 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (15709899071091808065861331500154469751077971180613649789815894521856881227957243799447022324456692035338278910717608148298257632318113 : Int) * 4913480992390494589468225 * (31189103990790647616958815838896118366798854935313846472236351911210319536930125625546491750847294877721357781175119519855968253569358907913046432153600000000000 : Int) = (15709899071091808065861331500154469751077971180613649789815894521856881227957243799447022324456692035338278910717608148298257632318113 : Int) * 31191073509114420397659890211310545134463763867934629692664949373124076482773546363322871278122789532408511851811045881888507199011576235524147650809957275390625 * (4913170737251465964814336 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) / ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2))) = N3.frac (15709899071091808065861331500154469751077971180613649789815894521856881227957243799447022324456692035338278910717608148298257632318113) (31189103990790647616958815838896118366798854935313846472236351911210319536930125625546491750847294877721357781175119519855968253569358907913046432153600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (31189103990790647616958815838896118366798854935313846472236351911210319536930125625546491750847294877721357781175119519855968253569358907913046432153600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (15594551995395323808479407919448059183399427467656923236118175955605159768465062812773245875423647438860678890587559759927984126784679453956523216076800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (15709899071091808065861331500154469751077971180613649789815894521856881227957243799447022324456692035338278910717608148298257632318113 : Int) * (15594551995395323808479407919448059183399427467656923236118175955605159768465062812773245875423647438860678890587559759927984126784679453956523216076800000000000 : Int) = (15709899071091808065861331500154469751077971180613649789815894521856881227957243799447022324456692035338278910717608148298257632318113 : Int) * 1 * 31189103990790647616958815838896118366798854935313846472236351911210319536930125625546491750847294877721357781175119519855968253569358907913046432153600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) / ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2)))) = N3.frac (15709899071091808065861331500154469751077971180613649789815894521856881227957243799447022324456692035338278910717608148298257632318113) (15594551995395323808479407919448059183399427467656923236118175955605159768465062812773245875423647438860678890587559759927984126784679453956523216076800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G007082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G007082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G007082F00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G007082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((558562844305 : Int) * 1099511627776 - (1117125688609 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G007082F00LogUp - q11EdgeS005G007082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1117125688609 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1117125688609 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1117125688609 : Int) = (1 : Int) * 1099511627776 * (1117125688609 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G007082F00LogUp - q11EdgeS005G007082F00LogDown) / q11EdgeS005G007082F00LogDown) = N3.frac (1) (1117125688609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (15594551995395323808479407919448059183399427467656923236118175955605159768465062812773245875423647438860678890587559759927984126784679453956523216076800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (171540071949348561893273487113928651017393702144226155597299935511656757453115690940505704629660121827467467796463157359207825394631473993521755376844800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((7768474699935840871851300994530097490790464070085608558130760692356694109855518960796777007973935944053096231062280728323620116641055288 : Int) * 15594551995395323808479407919448059183399427467656923236118175955605159768465062812773245875423647438860678890587559759927984126784679453956523216076800000000000 - (15709899071091808065861331500154469751077971180613649789815894521856881227957243799447022324456692035338278910717608148298257632318113 : Int) * 488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125) * (171540071949348561893273487113928651017393702144226155597299935511656757453115690940505704629660121827467467796463157359207825394631473993521755376844800000000000 : Int) = (2726274469200224009615964444186961135059568833169053190607732832485960225603649005703324247455185161462943010890698224600953522906804428505009381381968046715669 : Int) * 488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125 * 15594551995395323808479407919448059183399427467656923236118175955605159768465062812773245875423647438860678890587559759927984126784679453956523216076800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) / ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2))))) = N3.frac (2726274469200224009615964444186961135059568833169053190607732832485960225603649005703324247455185161462943010890698224600953522906804428505009381381968046715669) (171540071949348561893273487113928651017393702144226155597299935511656757453115690940505704629660121827467467796463157359207825394631473993521755376844800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G007082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (171540071949348561893273487113928651017393702144226155597299935511656757453115690940505704629660121827467467796463157359207825394631473993521755376844800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1675196015130357049738998897596959482591735372502208550754882182731023022003082919340876021774024627221361990199835521086013919869447988217985892352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2726274469200224009615964444186961135059568833169053190607732832485960225603649005703324247455185161462943010890698224600953522906804428505009381381968046715669 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 171540071949348561893273487113928651017393702144226155597299935511656757453115690940505704629660121827467467796463157359207825394631473993521755376844800000000000) * (1675196015130357049738998897596959482591735372502208550754882182731023022003082919340876021774024627221361990199835521086013919869447988217985892352000000000000000000000 : Int) = (2348938563659008382485905930171727769813509781875210313005261394263363623226596428796846201095091033226672649658823971768040503777675428841993721382619578301370692835693 : Int) * 171540071949348561893273487113928651017393702144226155597299935511656757453115690940505704629660121827467467796463157359207825394631473993521755376844800000000000 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) / ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2))))) + ((q11EdgeS005G007082F00LogK : Rat) * L2.lo)) = N3.frac (2348938563659008382485905930171727769813509781875210313005261394263363623226596428796846201095091033226672649658823971768040503777675428841993721382619578301370692835693) (1675196015130357049738998897596959482591735372502208550754882182731023022003082919340876021774024627221361990199835521086013919869447988217985892352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (15594551995395323808479407919448059183399427467656923236118175955605159768465062812773245875423647438860678890587559759927984126784679453956523216076800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (34308014389869712378654697422785730203478740428845231119459987102331351490623138188101140925932024365493493559292631471841565078926294798704351075368960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((7768474699935840871851300994530097490790464070085608558130760692356694109855518960796777007973935944053096231062280728323620116641055288 : Int) * 15594551995395323808479407919448059183399427467656923236118175955605159768465062812773245875423647438860678890587559759927984126784679453956523216076800000000000 + (15709899071091808065861331500154469751077971180613649789815894521856881227957243799447022324456692035338278910717608148298257632318113 : Int) * 488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125) * (34308014389869712378654697422785730203478740428845231119459987102331351490623138188101140925932024365493493559292631471841565078926294798704351075368960000000000 : Int) = (545254893840044801923192957960948139815869256423669238801213471240265239820788876330600745661314435304461319745037872529635660069788092858477728788727191542831 : Int) * 488800641321568455322751470449058346038283366642301829167003707336199010201466032617052814938337860066905608435287800602090033082080078125 * 15594551995395323808479407919448059183399427467656923236118175955605159768465062812773245875423647438860678890587559759927984126784679453956523216076800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) / ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2))))) = N3.frac (545254893840044801923192957960948139815869256423669238801213471240265239820788876330600745661314435304461319745037872529635660069788092858477728788727191542831) (34308014389869712378654697422785730203478740428845231119459987102331351490623138188101140925932024365493493559292631471841565078926294798704351075368960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (34308014389869712378654697422785730203478740428845231119459987102331351490623138188101140925932024365493493559292631471841565078926294798704351075368960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1117125688609 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4901144912838530339807813917540818600496962918406461588494283871761621641517591169728734417990289195070499079898947353120223582703756399814907296481280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((545254893840044801923192957960948139815869256423669238801213471240265239820788876330600745661314435304461319745037872529635660069788092858477728788727191542831 : Int) * 1117125688609 + (1 : Int) * 34308014389869712378654697422785730203478740428845231119459987102331351490623138188101140925932024365493493559292631471841565078926294798704351075368960000000000) * (4901144912838530339807813917540818600496962918406461588494283871761621641517591169728734417990289195070499079898947353120223582703756399814907296481280000000000 : Int) = (77893556267250824673088222240701427326516356662474799218700885309645356875638009978618832622835518919483166082678976841360416467104739185021582128309598791833 : Int) * 34308014389869712378654697422785730203478740428845231119459987102331351490623138188101140925932024365493493559292631471841565078926294798704351075368960000000000 * 1117125688609 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) / ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2))))) + ((q11EdgeS005G007082F00LogUp - q11EdgeS005G007082F00LogDown) / q11EdgeS005G007082F00LogDown)) = N3.frac (77893556267250824673088222240701427326516356662474799218700885309645356875638009978618832622835518919483166082678976841360416467104739185021582128309598791833) (4901144912838530339807813917540818600496962918406461588494283871761621641517591169728734417990289195070499079898947353120223582703756399814907296481280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G007082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4901144912838530339807813917540818600496962918406461588494283871761621641517591169728734417990289195070499079898947353120223582703756399814907296481280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (239313716447193864248428413942422783227390767500315507250697454675860431714726131334410860253432089603051712885690788726573417124206855459712270336000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((77893556267250824673088222240701427326516356662474799218700885309645356875638009978618832622835518919483166082678976841360416467104739185021582128309598791833 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4901144912838530339807813917540818600496962918406461588494283871761621641517591169728734417990289195070499079898947353120223582703756399814907296481280000000000) * (239313716447193864248428413942422783227390767500315507250697454675860431714726131334410860253432089603051712885690788726573417124206855459712270336000000000000000000000 : Int) = (335562651951501134515683552912557491035237796161086716149302946889241789334042627683271065013096555782660795949115458869348414586870468291168134365901751781593036352021 : Int) * 4901144912838530339807813917540818600496962918406461588494283871761621641517591169728734417990289195070499079898947353120223582703756399814907296481280000000000 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) / ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2))))) + ((q11EdgeS005G007082F00LogUp - q11EdgeS005G007082F00LogDown) / q11EdgeS005G007082F00LogDown)) + ((q11EdgeS005G007082F00LogK : Rat) * L2.hi)) = N3.frac (335562651951501134515683552912557491035237796161086716149302946889241789334042627683271065013096555782660795949115458869348414586870468291168134365901751781593036352021) (239313716447193864248428413942422783227390767500315507250697454675860431714726131334410860253432089603051712885690788726573417124206855459712270336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1675196015130357049738998897596959482591735372502208550754882182731023022003082919340876021774024627221361990199835521086013919869447988217985892352000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1541721231633 : Int) * 1675196015130357049738998897596959482591735372502208550754882182731023022003082919340876021774024627221361990199835521086013919869447988217985892352000000000000000000000 ≤ (2348938563659008382485905930171727769813509781875210313005261394263363623226596428796846201095091033226672649658823971768040503777675428841993721382619578301370692835693 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2348938563659008382485905930171727769813509781875210313005261394263363623226596428796846201095091033226672649658823971768040503777675428841993721382619578301370692835693 : Int) * 1099511627776 < ((1541721231633 : Int)+1) * 1675196015130357049738998897596959482591735372502208550754882182731023022003082919340876021774024627221361990199835521086013919869447988217985892352000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) / ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2))))) + ((q11EdgeS005G007082F00LogK : Rat) * L2.lo))) = N3.frac (1541721231633) 1099511627776 := root129_rdn_cert (1541721231633 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (239313716447193864248428413942422783227390767500315507250697454675860431714726131334410860253432089603051712885690788726573417124206855459712270336000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1541721231635 : Int)-1) * 239313716447193864248428413942422783227390767500315507250697454675860431714726131334410860253432089603051712885690788726573417124206855459712270336000000000000000000000 < (335562651951501134515683552912557491035237796161086716149302946889241789334042627683271065013096555782660795949115458869348414586870468291168134365901751781593036352021 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (335562651951501134515683552912557491035237796161086716149302946889241789334042627683271065013096555782660795949115458869348414586870468291168134365901751781593036352021 : Int) * 1099511627776 ≤ (1541721231635 : Int) * 239313716447193864248428413942422783227390767500315507250697454675860431714726131334410860253432089603051712885690788726573417124206855459712270336000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) / ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2))))) + ((q11EdgeS005G007082F00LogUp - q11EdgeS005G007082F00LogDown) / q11EdgeS005G007082F00LogDown)) + ((q11EdgeS005G007082F00LogK : Rat) * L2.hi))) = N3.frac (1541721231635) 1099511627776 := root129_rup_cert (1541721231635 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G007082F00LogPositive.lo = N3.frac (1541721231633) (1099511627776) := by simp only [q11EdgeS005G007082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G007082F00LogPositive.hi = N3.frac (1541721231635) (1099511627776) := by simp only [q11EdgeS005G007082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1541721231633 : Int) * 1099511627776 = (1541721231633 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) / ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2))))) + ((q11EdgeS005G007082F00LogK : Rat) * L2.lo))) = q11EdgeS005G007082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1541721231635 : Int) * 1099511627776 = (1541721231635 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F00LogY * q11EdgeS005G007082F00LogP6) / ((1 : Rat) - (q11EdgeS005G007082F00LogY ^ 2))))) + ((q11EdgeS005G007082F00LogUp - q11EdgeS005G007082F00LogDown) / q11EdgeS005G007082F00LogDown)) + ((q11EdgeS005G007082F00LogK : Rat) * L2.hi))) = q11EdgeS005G007082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G007082F00LogValue : QI := ⟨((1541721231633 : Rat) / 1099511627776), ((1541721231635 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082F00LogValue_exact : logI q11EdgeS005G007082F00LogArgument = q11EdgeS005G007082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082F00LogArgument q11EdgeS005G007082F00LogK q11EdgeS005G007082F00LogPositive q11EdgeS005G007082F00LogValue q11EdgeS005G007082F00LogK_exact q11EdgeS005G007082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F00LogArgument = N3.frac (61947431925164689768536694829057889481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (61947431925164689768536694829057889481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082F00LogPositive.lo = N3.frac (1541721231633) (1099511627776) := by simp only [q11EdgeS005G007082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082F00LogPositive.hi = N3.frac (1541721231635) (1099511627776) := by simp only [q11EdgeS005G007082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082F00LogValue.lo = N3.frac (1541721231633) (1099511627776) := by simp only [q11EdgeS005G007082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082F00LogValue.hi = N3.frac (1541721231635) (1099511627776) := by simp only [q11EdgeS005G007082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1541721231633 : Int) * 1099511627776 = (1541721231633 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082F00LogPositive.lo = q11EdgeS005G007082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1541721231635 : Int) * 1099511627776 = (1541721231635 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082F00LogPositive.hi = q11EdgeS005G007082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082F00AtanMagnitude : Rat := ((6478884426493822941 : Rat) / 4468947137000000000)
def q11EdgeS005G007082F00AtanReduced : Rat := ((4468947137000000000 : Rat) / 6478884426493822941)
def q11EdgeS005G007082F00AtanRatio : Rat := ((-1560864731481468823 : Rat) / 39322379116975291764)
def q11EdgeS005G007082F00AtanDown : Rat := ((-43644076483 : Rat) / 1099511627776)
def q11EdgeS005G007082F00AtanUp : Rat := ((-21822038241 : Rat) / 549755813888)
def q11EdgeS005G007082F00AtanIndex : Nat := 3
theorem q11EdgeS005G007082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082F00AtanArgument = q11EdgeS005G007082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082F00AtanArgument = N3.frac (6478884426493822941) (4468947137000000000) := by simp only [q11EdgeS005G007082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4468947137000000000 ≤ (6478884426493822941 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082F00AtanMagnitude = N3.frac (6478884426493822941) (4468947137000000000) := by simp only [q11EdgeS005G007082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6478884426493822941 : Int) * 4468947137000000000 = (6478884426493822941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082F00AtanArgument = q11EdgeS005G007082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082F00AtanMagnitude = q11EdgeS005G007082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G007082F00AtanMagnitude = N3.frac (6478884426493822941) (4468947137000000000) := by simp only [q11EdgeS005G007082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4468947137000000000 < (6478884426493822941 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6478884426493822941 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6478884426493822941 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4468947137000000000 * (6478884426493822941 : Int) = (4468947137000000000 : Int) * 1 * (6478884426493822941 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G007082F00AtanMagnitude) = N3.frac (4468947137000000000) (6478884426493822941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G007082F00AtanReduced = N3.frac (4468947137000000000) (6478884426493822941) := by simp only [q11EdgeS005G007082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (6478884426493822941 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (6478884426493822941 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4468947137000000000 : Int) * 6478884426493822941 = (4468947137000000000 : Int) * 6478884426493822941 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G007082F00AtanMagnitude) = q11EdgeS005G007082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G007082F00AtanIndex_exact : atIdx q11EdgeS005G007082F00AtanReduced = q11EdgeS005G007082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G007082F00AtanReduced = N3.frac (4468947137000000000) (6478884426493822941) := by simp only [q11EdgeS005G007082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (6478884426493822941 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 6478884426493822941 ≤ (4468947137000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (6478884426493822941 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 6478884426493822941 ≤ (4468947137000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (6478884426493822941 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 6478884426493822941 ≤ (4468947137000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G007082F00AtanIndex]
theorem q11EdgeS005G007082F00AtanRatio_exact : (q11EdgeS005G007082F00AtanReduced - (q11EdgeS005G007082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082F00AtanReduced * ((q11EdgeS005G007082F00AtanIndex : Rat) / 4)) = q11EdgeS005G007082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G007082F00AtanReduced = N3.frac (4468947137000000000) (6478884426493822941) := by simp only [q11EdgeS005G007082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G007082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G007082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G007082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6478884426493822941 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25915537705975291764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4468947137000000000 : Int) * 4 - (3 : Int) * 6478884426493822941) * (25915537705975291764 : Int) = (-1560864731481468823 : Int) * 6478884426493822941 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082F00AtanReduced - ((q11EdgeS005G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1560864731481468823) (25915537705975291764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6478884426493822941 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2159628142164607647 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4468947137000000000 : Int) * (3 : Int) * (2159628142164607647 : Int) = (1117236784250000000 : Int) * 6478884426493822941 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F00AtanReduced * ((q11EdgeS005G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1117236784250000000) (2159628142164607647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2159628142164607647 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2159628142164607647 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2159628142164607647 + (1117236784250000000 : Int) * 1) * (2159628142164607647 : Int) = (3276864926414607647 : Int) * 1 * 2159628142164607647 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082F00AtanReduced * ((q11EdgeS005G007082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3276864926414607647) (2159628142164607647) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (25915537705975291764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2159628142164607647 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39322379116975291764 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3276864926414607647 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1560864731481468823 : Int) * 2159628142164607647 * (39322379116975291764 : Int) = (-1560864731481468823 : Int) * 25915537705975291764 * (3276864926414607647 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082F00AtanReduced - ((q11EdgeS005G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082F00AtanReduced * ((q11EdgeS005G007082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1560864731481468823) (39322379116975291764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082F00AtanRatio = N3.frac (-1560864731481468823) (39322379116975291764) := by simp only [q11EdgeS005G007082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (39322379116975291764 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (39322379116975291764 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1560864731481468823 : Int) * 39322379116975291764 = (-1560864731481468823 : Int) * 39322379116975291764 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082F00AtanReduced - ((q11EdgeS005G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082F00AtanReduced * ((q11EdgeS005G007082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082F00AtanDown_exact : rdn q11EdgeS005G007082F00AtanRatio = q11EdgeS005G007082F00AtanDown := by
  have hBridge1 : q11EdgeS005G007082F00AtanRatio = N3.frac (-1560864731481468823) (39322379116975291764) := by simp only [q11EdgeS005G007082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (39322379116975291764 : Nat) := by decide +kernel
  have hInt3 : (-43644076483 : Int) * 39322379116975291764 ≤ (-1560864731481468823 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1560864731481468823 : Int) * 1099511627776 < ((-43644076483 : Int)+1) * 39322379116975291764 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082F00AtanRatio) = N3.frac (-43644076483) 1099511627776 := root129_rdn_cert (-43644076483 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-43644076483 : Int) * 1099511627776 = (-43644076483 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082F00AtanRatio) = q11EdgeS005G007082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082F00AtanUp_exact : rup q11EdgeS005G007082F00AtanRatio = q11EdgeS005G007082F00AtanUp := by
  have hBridge1 : q11EdgeS005G007082F00AtanRatio = N3.frac (-1560864731481468823) (39322379116975291764) := by simp only [q11EdgeS005G007082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (39322379116975291764 : Nat) := by decide +kernel
  have hInt3 : ((-43644076482 : Int)-1) * 39322379116975291764 < (-1560864731481468823 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1560864731481468823 : Int) * 1099511627776 ≤ (-43644076482 : Int) * 39322379116975291764 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082F00AtanRatio) = N3.frac (-43644076482) 1099511627776 := root129_rup_cert (-43644076482 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082F00AtanUp = N3.frac (-21822038241) (549755813888) := by simp only [q11EdgeS005G007082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-43644076482 : Int) * 549755813888 = (-21822038241 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082F00AtanRatio) = q11EdgeS005G007082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082F00AtanH0 : Rat := ((1277542998046335065844767644216014363709596297706607219654943442054731398711531701948081410235380499341470092080243065559499 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G007082F00AtanH1 : Rat := ((352105050962386011154317257210761436168305004256649239326968337952327442620266080151506589165114189 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G007082F00AtanH2 : Rat := ((174721240530959596163924538984145477013706814688698798052314631746196295259 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G007082F00AtanH3 : Rat := ((144511577507443854207005087335448664091989638919919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G007082F00AtanH4 : Rat := ((13281040767052435338924335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G007082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082F00AtanP1 : Rat := ((1904805412053953649289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G007082F00AtanP2 : Rat := ((3628283657790032150328585300407600410205521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G007082F00AtanP3 : Rat := ((6911174347825368343593300345958906084702608814361933216445524569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G007082F00AtanP4 : Rat := ((13164442301386215128707697249351472416657168867415646401301446453282308987769458881441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G007082F00AtanP5 : Rat := ((25075700942352467382372966176215599242603593532715311889497512173367400518868313707714529133566573944945449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G007082F00AtanP6 : Rat := ((47764330866039405455817031206720781993800621746550733455098037633932307466951844959509038869610141871232505268328859949582635761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G007082F00AtanH6_exact : hsum (-q11EdgeS005G007082F00AtanDown ^ 2) 6 0 = q11EdgeS005G007082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge8 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (-1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082F00AtanH5_exact : hsum (-q11EdgeS005G007082F00AtanDown ^ 2) 5 1 = q11EdgeS005G007082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge8 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (-1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1904805412053953649289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH6)) = q11EdgeS005G007082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F00AtanDown ^ 2) 5 0 q11EdgeS005G007082F00AtanH6 q11EdgeS005G007082F00AtanH5 q11EdgeS005G007082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_67026aea943d2eef : q11EdgeS005G007082F00AtanH4 = N3.frac (13281040767052435338924335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanH4_exact : hsum (-q11EdgeS005G007082F00AtanDown ^ 2) 4 2 = q11EdgeS005G007082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge8 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (-1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F00AtanH4 = N3.frac (13281040767052435338924335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67026aea943d2eef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1904805412053953649289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1904805412053953649289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH5) = N3.frac (-1904805412053953649289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1904805412053953649289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281040767052435338924335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH5)) = N3.frac (13281040767052435338924335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281040767052435338924335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281040767052435338924335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH5)) = q11EdgeS005G007082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F00AtanDown ^ 2) 4 1 q11EdgeS005G007082F00AtanH5 q11EdgeS005G007082F00AtanH4 q11EdgeS005G007082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4dc59b1645c899cc : q11EdgeS005G007082F00AtanH3 = N3.frac (144511577507443854207005087335448664091989638919919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanH3_exact : hsum (-q11EdgeS005G007082F00AtanDown ^ 2) 3 3 = q11EdgeS005G007082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge8 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (-1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F00AtanH3 = N3.frac (144511577507443854207005087335448664091989638919919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dc59b1645c899cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F00AtanH4 = N3.frac (13281040767052435338924335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67026aea943d2eef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1904805412053953649289 : Int) * (13281040767052435338924335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-25297798330790670737101586209050693421097547815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH4) = N3.frac (-25297798330790670737101586209050693421097547815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-25297798330790670737101586209050693421097547815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144511577507443854207005087335448664091989638919919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH4)) = N3.frac (144511577507443854207005087335448664091989638919919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144511577507443854207005087335448664091989638919919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144511577507443854207005087335448664091989638919919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH4)) = q11EdgeS005G007082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F00AtanDown ^ 2) 3 2 q11EdgeS005G007082F00AtanH4 q11EdgeS005G007082F00AtanH3 q11EdgeS005G007082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2069205c52d2f637 : q11EdgeS005G007082F00AtanH2 = N3.frac (174721240530959596163924538984145477013706814688698798052314631746196295259) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanH2_exact : hsum (-q11EdgeS005G007082F00AtanDown ^ 2) 2 4 = q11EdgeS005G007082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge8 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (-1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F00AtanH2 = N3.frac (174721240530959596163924538984145477013706814688698798052314631746196295259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2069205c52d2f637
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F00AtanH3 = N3.frac (144511577507443854207005087335448664091989638919919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dc59b1645c899cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1904805412053953649289 : Int) * (144511577507443854207005087335448664091989638919919 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-39323776420090492964382717880691210642818220397495760344876436354612513 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH3) = N3.frac (-39323776420090492964382717880691210642818220397495760344876436354612513) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-39323776420090492964382717880691210642818220397495760344876436354612513 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174721240530959596163924538984145477013706814688698798052314631746196295259 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH3)) = N3.frac (174721240530959596163924538984145477013706814688698798052314631746196295259) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174721240530959596163924538984145477013706814688698798052314631746196295259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174721240530959596163924538984145477013706814688698798052314631746196295259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH3)) = q11EdgeS005G007082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F00AtanDown ^ 2) 2 3 q11EdgeS005G007082F00AtanH3 q11EdgeS005G007082F00AtanH2 q11EdgeS005G007082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6f34de673a992476 : q11EdgeS005G007082F00AtanH1 = N3.frac (352105050962386011154317257210761436168305004256649239326968337952327442620266080151506589165114189) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanH1_exact : hsum (-q11EdgeS005G007082F00AtanDown ^ 2) 1 5 = q11EdgeS005G007082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge8 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (-1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F00AtanH1 = N3.frac (352105050962386011154317257210761436168305004256649239326968337952327442620266080151506589165114189) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f34de673a992476
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F00AtanH2 = N3.frac (174721240530959596163924538984145477013706814688698798052314631746196295259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2069205c52d2f637
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1904805412053953649289 : Int) * (174721240530959596163924538984145477013706814688698798052314631746196295259 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-332809964564152440861324307214662741141241932198467714293527338338812133539610602282155179420851 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH2) = N3.frac (-332809964564152440861324307214662741141241932198467714293527338338812133539610602282155179420851) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-332809964564152440861324307214662741141241932198467714293527338338812133539610602282155179420851 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352105050962386011154317257210761436168305004256649239326968337952327442620266080151506589165114189 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH2)) = N3.frac (352105050962386011154317257210761436168305004256649239326968337952327442620266080151506589165114189) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352105050962386011154317257210761436168305004256649239326968337952327442620266080151506589165114189 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352105050962386011154317257210761436168305004256649239326968337952327442620266080151506589165114189 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH2)) = q11EdgeS005G007082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F00AtanDown ^ 2) 1 4 q11EdgeS005G007082F00AtanH2 q11EdgeS005G007082F00AtanH1 q11EdgeS005G007082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_08867b31d4ee0b9f : q11EdgeS005G007082F00AtanH0 = N3.frac (1277542998046335065844767644216014363709596297706607219654943442054731398711531701948081410235380499341470092080243065559499) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanH0_exact : hsum (-q11EdgeS005G007082F00AtanDown ^ 2) 0 6 = q11EdgeS005G007082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge8 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (-1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F00AtanH0 = N3.frac (1277542998046335065844767644216014363709596297706607219654943442054731398711531701948081410235380499341470092080243065559499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08867b31d4ee0b9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F00AtanH1 = N3.frac (352105050962386011154317257210761436168305004256649239326968337952327442620266080151506589165114189) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f34de673a992476
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1904805412053953649289 : Int) * (352105050962386011154317257210761436168305004256649239326968337952327442620266080151506589165114189 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-670691606684686034912345925476514083608069743858419196232939432889174186804689393593039638287727219301978046266943661621 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH1) = N3.frac (-670691606684686034912345925476514083608069743858419196232939432889174186804689393593039638287727219301978046266943661621) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-670691606684686034912345925476514083608069743858419196232939432889174186804689393593039638287727219301978046266943661621 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277542998046335065844767644216014363709596297706607219654943442054731398711531701948081410235380499341470092080243065559499 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH1)) = N3.frac (1277542998046335065844767644216014363709596297706607219654943442054731398711531701948081410235380499341470092080243065559499) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277542998046335065844767644216014363709596297706607219654943442054731398711531701948081410235380499341470092080243065559499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277542998046335065844767644216014363709596297706607219654943442054731398711531701948081410235380499341470092080243065559499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082F00AtanDown ^ 2)) * q11EdgeS005G007082F00AtanH1)) = q11EdgeS005G007082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F00AtanDown ^ 2) 0 5 q11EdgeS005G007082F00AtanH1 q11EdgeS005G007082F00AtanH0 q11EdgeS005G007082F00AtanH1_exact hBridge33
theorem q11EdgeS005G007082F00AtanP0_exact : (q11EdgeS005G007082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G007082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d22f3fb35bb62817 : q11EdgeS005G007082F00AtanP1 = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanP1_exact : (q11EdgeS005G007082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G007082F00AtanP1 = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d22f3fb35bb62817
  have hBridge2 : q11EdgeS005G007082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge10 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1904805412053953649289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F00AtanP0 * (q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1904805412053953649289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1904805412053953649289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F00AtanP0 * (q11EdgeS005G007082F00AtanDown ^ 2)) = q11EdgeS005G007082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00AtanDown ^ 2) 0 q11EdgeS005G007082F00AtanP0 q11EdgeS005G007082F00AtanP1 q11EdgeS005G007082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a10bde2d655ec6d7 : q11EdgeS005G007082F00AtanP2 = N3.frac (3628283657790032150328585300407600410205521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanP2_exact : (q11EdgeS005G007082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G007082F00AtanP2 = N3.frac (3628283657790032150328585300407600410205521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a10bde2d655ec6d7
  have hBridge2 : q11EdgeS005G007082F00AtanP1 = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d22f3fb35bb62817
  have hBridge3 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge10 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1904805412053953649289 : Int) * (1904805412053953649289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3628283657790032150328585300407600410205521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F00AtanP1 * (q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (3628283657790032150328585300407600410205521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3628283657790032150328585300407600410205521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3628283657790032150328585300407600410205521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F00AtanP1 * (q11EdgeS005G007082F00AtanDown ^ 2)) = q11EdgeS005G007082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00AtanDown ^ 2) 1 q11EdgeS005G007082F00AtanP1 q11EdgeS005G007082F00AtanP2 q11EdgeS005G007082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_792a85e67ba4a42c : q11EdgeS005G007082F00AtanP3 = N3.frac (6911174347825368343593300345958906084702608814361933216445524569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanP3_exact : (q11EdgeS005G007082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G007082F00AtanP3 = N3.frac (6911174347825368343593300345958906084702608814361933216445524569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_792a85e67ba4a42c
  have hBridge2 : q11EdgeS005G007082F00AtanP2 = N3.frac (3628283657790032150328585300407600410205521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a10bde2d655ec6d7
  have hBridge3 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge10 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3628283657790032150328585300407600410205521 : Int) * (1904805412053953649289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6911174347825368343593300345958906084702608814361933216445524569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F00AtanP2 * (q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (6911174347825368343593300345958906084702608814361933216445524569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6911174347825368343593300345958906084702608814361933216445524569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6911174347825368343593300345958906084702608814361933216445524569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F00AtanP2 * (q11EdgeS005G007082F00AtanDown ^ 2)) = q11EdgeS005G007082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00AtanDown ^ 2) 2 q11EdgeS005G007082F00AtanP2 q11EdgeS005G007082F00AtanP3 q11EdgeS005G007082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_888f271edc0634ff : q11EdgeS005G007082F00AtanP4 = N3.frac (13164442301386215128707697249351472416657168867415646401301446453282308987769458881441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanP4_exact : (q11EdgeS005G007082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G007082F00AtanP4 = N3.frac (13164442301386215128707697249351472416657168867415646401301446453282308987769458881441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_888f271edc0634ff
  have hBridge2 : q11EdgeS005G007082F00AtanP3 = N3.frac (6911174347825368343593300345958906084702608814361933216445524569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_792a85e67ba4a42c
  have hBridge3 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge10 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6911174347825368343593300345958906084702608814361933216445524569 : Int) * (1904805412053953649289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13164442301386215128707697249351472416657168867415646401301446453282308987769458881441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F00AtanP3 * (q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (13164442301386215128707697249351472416657168867415646401301446453282308987769458881441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13164442301386215128707697249351472416657168867415646401301446453282308987769458881441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13164442301386215128707697249351472416657168867415646401301446453282308987769458881441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F00AtanP3 * (q11EdgeS005G007082F00AtanDown ^ 2)) = q11EdgeS005G007082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00AtanDown ^ 2) 3 q11EdgeS005G007082F00AtanP3 q11EdgeS005G007082F00AtanP4 q11EdgeS005G007082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_21466d1ebd321796 : q11EdgeS005G007082F00AtanP5 = N3.frac (25075700942352467382372966176215599242603593532715311889497512173367400518868313707714529133566573944945449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanP5_exact : (q11EdgeS005G007082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G007082F00AtanP5 = N3.frac (25075700942352467382372966176215599242603593532715311889497512173367400518868313707714529133566573944945449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21466d1ebd321796
  have hBridge2 : q11EdgeS005G007082F00AtanP4 = N3.frac (13164442301386215128707697249351472416657168867415646401301446453282308987769458881441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_888f271edc0634ff
  have hBridge3 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge10 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13164442301386215128707697249351472416657168867415646401301446453282308987769458881441 : Int) * (1904805412053953649289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25075700942352467382372966176215599242603593532715311889497512173367400518868313707714529133566573944945449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F00AtanP4 * (q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (25075700942352467382372966176215599242603593532715311889497512173367400518868313707714529133566573944945449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25075700942352467382372966176215599242603593532715311889497512173367400518868313707714529133566573944945449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25075700942352467382372966176215599242603593532715311889497512173367400518868313707714529133566573944945449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F00AtanP4 * (q11EdgeS005G007082F00AtanDown ^ 2)) = q11EdgeS005G007082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00AtanDown ^ 2) 4 q11EdgeS005G007082F00AtanP4 q11EdgeS005G007082F00AtanP5 q11EdgeS005G007082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e94404f4802413d3 : q11EdgeS005G007082F00AtanP6 = N3.frac (47764330866039405455817031206720781993800621746550733455098037633932307466951844959509038869610141871232505268328859949582635761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanP6_exact : (q11EdgeS005G007082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G007082F00AtanP6 = N3.frac (47764330866039405455817031206720781993800621746550733455098037633932307466951844959509038869610141871232505268328859949582635761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e94404f4802413d3
  have hBridge2 : q11EdgeS005G007082F00AtanP5 = N3.frac (25075700942352467382372966176215599242603593532715311889497512173367400518868313707714529133566573944945449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21466d1ebd321796
  have hBridge3 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43644076483 : Int) * (-43644076483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1904805412053953649289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F00AtanDown ^ 2) = (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanDown) := pow_two q11EdgeS005G007082F00AtanDown
  have hBridge10 : (q11EdgeS005G007082F00AtanDown ^ 2) = N3.frac (1904805412053953649289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25075700942352467382372966176215599242603593532715311889497512173367400518868313707714529133566573944945449 : Int) * (1904805412053953649289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (47764330866039405455817031206720781993800621746550733455098037633932307466951844959509038869610141871232505268328859949582635761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F00AtanP5 * (q11EdgeS005G007082F00AtanDown ^ 2)) = N3.frac (47764330866039405455817031206720781993800621746550733455098037633932307466951844959509038869610141871232505268328859949582635761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47764330866039405455817031206720781993800621746550733455098037633932307466951844959509038869610141871232505268328859949582635761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (47764330866039405455817031206720781993800621746550733455098037633932307466951844959509038869610141871232505268328859949582635761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F00AtanP5 * (q11EdgeS005G007082F00AtanDown ^ 2)) = q11EdgeS005G007082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F00AtanDown ^ 2) 5 q11EdgeS005G007082F00AtanP5 q11EdgeS005G007082F00AtanP6 q11EdgeS005G007082F00AtanP5_exact hBridge19
def q11EdgeS005G007082F00AtanSeries : QI := ⟨((-876281896748701400236855719337343846977189722031106078771312750229732669614165799948086181448979136451603459581136444097600030702263645708056057168589580459581 : Rat) / (6435 * 2 ^ 520)), ((-876281896728612946251788500946429244187999969485895452689890129188134874748471388057812546382509833550527063497188910537487103651352688761137558761646843699651 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G007082F00AtanShifted : QI := ⟨((1271919263658434343723943670631290090596705693098726829009956091671900077040936210461275174021274495654566427908635508050923682847192299355902649305906260706738454411886229587 : Rat) / (613689422607421875 * 2 ^ 520)), ((1271919263660350127988236836301912424080129309352222523051969930355963881669348561885511769199788142853127212413313830231743421038111512327366132964060922368019749896050149293 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G007082F00AtanPositive : QI := ⟨((2036848304691149433436472967678858784052646806923766985217713259168695711785608817058574794757338621644969477014950897541146466884707358445077263032884069652478095779970709587 : Rat) / (613689422607421875 * 2 ^ 520)), ((2036848304693065217711298267630386954002837861026805479531984143635903077374183658459660700425784309223867183041687816347599182981806995945012903213975117565908475801653446573 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G007082F00AtanValue : QI := ⟨((1063193050569 : Rat) / 1099511627776), ((1063193050571 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_60a0b18a6fc95125 : q11EdgeS005G007082F00AtanSeries.lo = N3.frac (-876281896748701400236855719337343846977189722031106078771312750229732669614165799948086181448979136451603459581136444097600030702263645708056057168589580459581) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19eca10ee40acc47 : q11EdgeS005G007082F00AtanSeries.hi = N3.frac (-876281896728612946251788500946429244187999969485895452689890129188134874748471388057812546382509833550527063497188910537487103651352688761137558761646843699651) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanSeries_exact : atser q11EdgeS005G007082F00AtanRatio = q11EdgeS005G007082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082F00AtanRatio q11EdgeS005G007082F00AtanDown q11EdgeS005G007082F00AtanUp q11EdgeS005G007082F00AtanH0 q11EdgeS005G007082F00AtanP6 q11EdgeS005G007082F00AtanSeries
    q11EdgeS005G007082F00AtanDown_exact q11EdgeS005G007082F00AtanUp_exact q11EdgeS005G007082F00AtanH0_exact q11EdgeS005G007082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F00AtanDown = N3.frac (-43644076483) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082F00AtanUp = N3.frac (-21822038241) (549755813888) := by simp only [q11EdgeS005G007082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082F00AtanH0 = N3.frac (1277542998046335065844767644216014363709596297706607219654943442054731398711531701948081410235380499341470092080243065559499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08867b31d4ee0b9f
  have hBridge7 : q11EdgeS005G007082F00AtanP6 = N3.frac (47764330866039405455817031206720781993800621746550733455098037633932307466951844959509038869610141871232505268328859949582635761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e94404f4802413d3
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-43644076483 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-43644076483 : Int) * (1277542998046335065844767644216014363709596297706607219654943442054731398711531701948081410235380499341470092080243065559499 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-55757184317055367191573880069527463463168200418160802989060332454075975837387657253901225163423445545865851832407180926509157543162017 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanH0) = N3.frac (-55757184317055367191573880069527463463168200418160802989060332454075975837387657253901225163423445545865851832407180926509157543162017) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G007082F00AtanDown) = N3.frac (43644076483) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-43644076483) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (43644076483 : Int) * (47764330866039405455817031206720781993800621746550733455098037633932307466951844959509038869610141871232505268328859949582635761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2084630109476741439005525987240119592963003567359413252354045600758553983132318316290770530555084896220552197406645201235780079081814908563 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G007082F00AtanDown) * q11EdgeS005G007082F00AtanP6) = N3.frac (2084630109476741439005525987240119592963003567359413252354045600758553983132318316290770530555084896220552197406645201235780079081814908563) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2084630109476741439005525987240119592963003567359413252354045600758553983132318316290770530555084896220552197406645201235780079081814908563 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2084630109476741439005525987240119592963003567359413252354045600758553983132318316290770530555084896220552197406645201235780079081814908563 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G007082F00AtanDown) * q11EdgeS005G007082F00AtanP6) / (13 : Rat)) = N3.frac (2084630109476741439005525987240119592963003567359413252354045600758553983132318316290770530555084896220552197406645201235780079081814908563) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-55757184317055367191573880069527463463168200418160802989060332454075975837387657253901225163423445545865851832407180926509157543162017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2084630109476741439005525987240119592963003567359413252354045600758553983132318316290770530555084896220552197406645201235780079081814908563 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-876281896748701400236855719337343846977189722031106078771312750229732669614165799948086181448979136451603459581136444097600030702263645708056057168589580459581 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanH0) - (((-q11EdgeS005G007082F00AtanDown) * q11EdgeS005G007082F00AtanP6) / (13 : Rat))) = N3.frac (-876281896748701400236855719337343846977189722031106078771312750229732669614165799948086181448979136451603459581136444097600030702263645708056057168589580459581) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-55757184317055367191573880069527463463168200418160802989060332454075975837387657253901225163423445545865851832407180926509157543162017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2084630109476741439005525987240119592963003567359413252354045600758553983132318316290770530555084896220552197406645201235780079081814908563 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-876281896748701398173071910955369822361718994663387681737939218543913549783660655197117738147984003323740634331602396839253355269684896484633778877592820982211 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanH0) + (((-q11EdgeS005G007082F00AtanDown) * q11EdgeS005G007082F00AtanP6) / (13 : Rat))) = N3.frac (-876281896748701398173071910955369822361718994663387681737939218543913549783660655197117738147984003323740634331602396839253355269684896484633778877592820982211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-21822038241 : Int) * 1099511627776 - (-43644076483 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G007082F00AtanUp - q11EdgeS005G007082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-876281896748701398173071910955369822361718994663387681737939218543913549783660655197117738147984003323740634331602396839253355269684896484633778877592820982211 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-876281896728612946251788500946429244187999969485895452689890129188134874748471388057812546382509833550527063497188910537487103651352688761137558761646843699651 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanH0) + (((-q11EdgeS005G007082F00AtanDown) * q11EdgeS005G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G007082F00AtanUp - q11EdgeS005G007082F00AtanDown)) = N3.frac (-876281896728612946251788500946429244187999969485895452689890129188134874748471388057812546382509833550527063497188910537487103651352688761137558761646843699651) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G007082F00AtanSeries.lo = N3.frac (-876281896748701400236855719337343846977189722031106078771312750229732669614165799948086181448979136451603459581136444097600030702263645708056057168589580459581) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60a0b18a6fc95125
  have hBridge53 : q11EdgeS005G007082F00AtanSeries.hi = N3.frac (-876281896728612946251788500946429244187999969485895452689890129188134874748471388057812546382509833550527063497188910537487103651352688761137558761646843699651) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19eca10ee40acc47
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-876281896748701400236855719337343846977189722031106078771312750229732669614165799948086181448979136451603459581136444097600030702263645708056057168589580459581 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-876281896748701400236855719337343846977189722031106078771312750229732669614165799948086181448979136451603459581136444097600030702263645708056057168589580459581 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanH0) - (((-q11EdgeS005G007082F00AtanDown) * q11EdgeS005G007082F00AtanP6) / (13 : Rat))) = q11EdgeS005G007082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-876281896728612946251788500946429244187999969485895452689890129188134874748471388057812546382509833550527063497188910537487103651352688761137558761646843699651 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-876281896728612946251788500946429244187999969485895452689890129188134874748471388057812546382509833550527063497188910537487103651352688761137558761646843699651 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G007082F00AtanDown * q11EdgeS005G007082F00AtanH0) + (((-q11EdgeS005G007082F00AtanDown) * q11EdgeS005G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G007082F00AtanUp - q11EdgeS005G007082F00AtanDown)) = q11EdgeS005G007082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_29a93c62189ad604 : q11EdgeS005G007082F00AtanShifted.lo = N3.frac (1271919263658434343723943670631290090596705693098726829009956091671900077040936210461275174021274495654566427908635508050923682847192299355902649305906260706738454411886229587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b469119d075e55a7 : q11EdgeS005G007082F00AtanShifted.hi = N3.frac (1271919263660350127988236836301912424080129309352222523051969930355963881669348561885511769199788142853127212413313830231743421038111512327366132964060922368019749896050149293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanShifted_exact : atanS q11EdgeS005G007082F00AtanReduced = q11EdgeS005G007082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082F00AtanReduced q11EdgeS005G007082F00AtanRatio q11EdgeS005G007082F00AtanIndex q11EdgeS005G007082F00AtanSeries q11EdgeS005G007082F00AtanShifted
    q11EdgeS005G007082F00AtanIndex_exact q11EdgeS005G007082F00AtanRatio_exact q11EdgeS005G007082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082F00AtanSeries.lo = N3.frac (-876281896748701400236855719337343846977189722031106078771312750229732669614165799948086181448979136451603459581136444097600030702263645708056057168589580459581) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60a0b18a6fc95125
  have hBridge9 : q11EdgeS005G007082F00AtanSeries.hi = N3.frac (-876281896728612946251788500946429244187999969485895452689890129188134874748471388057812546382509833550527063497188910537487103651352688761137558761646843699651) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19eca10ee40acc47
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-876281896748701400236855719337343846977189722031106078771312750229732669614165799948086181448979136451603459581136444097600030702263645708056057168589580459581 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1271919263658434343723943670631290090596705693098726829009956091671900077040936210461275174021274495654566427908635508050923682847192299355902649305906260706738454411886229587 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G007082F00AtanSeries.lo) = N3.frac (1271919263658434343723943670631290090596705693098726829009956091671900077040936210461275174021274495654566427908635508050923682847192299355902649305906260706738454411886229587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-876281896728612946251788500946429244187999969485895452689890129188134874748471388057812546382509833550527063497188910537487103651352688761137558761646843699651 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1271919263660350127988236836301912424080129309352222523051969930355963881669348561885511769199788142853127212413313830231743421038111512327366132964060922368019749896050149293 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G007082F00AtanSeries.hi) = N3.frac (1271919263660350127988236836301912424080129309352222523051969930355963881669348561885511769199788142853127212413313830231743421038111512327366132964060922368019749896050149293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082F00AtanShifted.lo = N3.frac (1271919263658434343723943670631290090596705693098726829009956091671900077040936210461275174021274495654566427908635508050923682847192299355902649305906260706738454411886229587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29a93c62189ad604
  have hBridge21 : q11EdgeS005G007082F00AtanShifted.hi = N3.frac (1271919263660350127988236836301912424080129309352222523051969930355963881669348561885511769199788142853127212413313830231743421038111512327366132964060922368019749896050149293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b469119d075e55a7
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1271919263658434343723943670631290090596705693098726829009956091671900077040936210461275174021274495654566427908635508050923682847192299355902649305906260706738454411886229587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1271919263658434343723943670631290090596705693098726829009956091671900077040936210461275174021274495654566427908635508050923682847192299355902649305906260706738454411886229587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G007082F00AtanSeries.lo) = q11EdgeS005G007082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1271919263660350127988236836301912424080129309352222523051969930355963881669348561885511769199788142853127212413313830231743421038111512327366132964060922368019749896050149293 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1271919263660350127988236836301912424080129309352222523051969930355963881669348561885511769199788142853127212413313830231743421038111512327366132964060922368019749896050149293 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G007082F00AtanSeries.hi) = q11EdgeS005G007082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5c38b1d146cc00a0 : q11EdgeS005G007082F00AtanPositive.lo = N3.frac (2036848304691149433436472967678858784052646806923766985217713259168695711785608817058574794757338621644969477014950897541146466884707358445077263032884069652478095779970709587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4917cc3a47173a2 : q11EdgeS005G007082F00AtanPositive.hi = N3.frac (2036848304693065217711298267630386954002837861026805479531984143635903077374183658459660700425784309223867183041687816347599182981806995945012903213975117565908475801653446573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F00AtanPositive_exact : atanP q11EdgeS005G007082F00AtanMagnitude = q11EdgeS005G007082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082F00AtanMagnitude q11EdgeS005G007082F00AtanReduced q11EdgeS005G007082F00AtanShifted q11EdgeS005G007082F00AtanPositive
    q11EdgeS005G007082F00AtanReduced_exact q11EdgeS005G007082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F00AtanMagnitude = N3.frac (6478884426493822941) (4468947137000000000) := by simp only [q11EdgeS005G007082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4468947137000000000 < (6478884426493822941 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G007082F00AtanShifted.lo = N3.frac (1271919263658434343723943670631290090596705693098726829009956091671900077040936210461275174021274495654566427908635508050923682847192299355902649305906260706738454411886229587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29a93c62189ad604
  have hBridge24 : q11EdgeS005G007082F00AtanShifted.hi = N3.frac (1271919263660350127988236836301912424080129309352222523051969930355963881669348561885511769199788142853127212413313830231743421038111512327366132964060922368019749896050149293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b469119d075e55a7
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1271919263660350127988236836301912424080129309352222523051969930355963881669348561885511769199788142853127212413313830231743421038111512327366132964060922368019749896050149293 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2036848304691149433436472967678858784052646806923766985217713259168695711785608817058574794757338621644969477014950897541146466884707358445077263032884069652478095779970709587 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082F00AtanShifted.hi) = N3.frac (2036848304691149433436472967678858784052646806923766985217713259168695711785608817058574794757338621644969477014950897541146466884707358445077263032884069652478095779970709587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1271919263658434343723943670631290090596705693098726829009956091671900077040936210461275174021274495654566427908635508050923682847192299355902649305906260706738454411886229587 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2036848304693065217711298267630386954002837861026805479531984143635903077374183658459660700425784309223867183041687816347599182981806995945012903213975117565908475801653446573 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082F00AtanShifted.lo) = N3.frac (2036848304693065217711298267630386954002837861026805479531984143635903077374183658459660700425784309223867183041687816347599182981806995945012903213975117565908475801653446573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G007082F00AtanPositive.lo = N3.frac (2036848304691149433436472967678858784052646806923766985217713259168695711785608817058574794757338621644969477014950897541146466884707358445077263032884069652478095779970709587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c38b1d146cc00a0
  have hBridge46 : q11EdgeS005G007082F00AtanPositive.hi = N3.frac (2036848304693065217711298267630386954002837861026805479531984143635903077374183658459660700425784309223867183041687816347599182981806995945012903213975117565908475801653446573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4917cc3a47173a2
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2036848304691149433436472967678858784052646806923766985217713259168695711785608817058574794757338621644969477014950897541146466884707358445077263032884069652478095779970709587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2036848304691149433436472967678858784052646806923766985217713259168695711785608817058574794757338621644969477014950897541146466884707358445077263032884069652478095779970709587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082F00AtanShifted.hi) = q11EdgeS005G007082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2036848304693065217711298267630386954002837861026805479531984143635903077374183658459660700425784309223867183041687816347599182981806995945012903213975117565908475801653446573 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2036848304693065217711298267630386954002837861026805479531984143635903077374183658459660700425784309223867183041687816347599182981806995945012903213975117565908475801653446573 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082F00AtanShifted.lo) = q11EdgeS005G007082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G007082F00AtanValue_exact : atanI q11EdgeS005G007082F00AtanArgument = q11EdgeS005G007082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082F00AtanArgument q11EdgeS005G007082F00AtanMagnitude q11EdgeS005G007082F00AtanPositive q11EdgeS005G007082F00AtanValue
    q11EdgeS005G007082F00AtanMagnitude_exact q11EdgeS005G007082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F00AtanArgument = N3.frac (6478884426493822941) (4468947137000000000) := by simp only [q11EdgeS005G007082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4468947137000000000 ≤ (6478884426493822941 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082F00AtanPositive.lo = N3.frac (2036848304691149433436472967678858784052646806923766985217713259168695711785608817058574794757338621644969477014950897541146466884707358445077263032884069652478095779970709587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c38b1d146cc00a0
  have hBridge10 : q11EdgeS005G007082F00AtanPositive.hi = N3.frac (2036848304693065217711298267630386954002837861026805479531984143635903077374183658459660700425784309223867183041687816347599182981806995945012903213975117565908475801653446573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4917cc3a47173a2
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1063193050569 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2036848304691149433436472967678858784052646806923766985217713259168695711785608817058574794757338621644969477014950897541146466884707358445077263032884069652478095779970709587 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28242150373186674498845397431311745099781917501555254329857245206103282270849510320504570937488306595312176621049661878164015100397446313298406673347259220431235604138688512 rfl
  have hInt13 : (2036848304691149433436472967678858784052646806923766985217713259168695711785608817058574794757338621644969477014950897541146466884707358445077263032884069652478095779970709587 : Int) * 1099511627776 < ((1063193050569 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2078184705807980618854642172477248309351627239127156937702640750163758815715558565746879733474231018531283404615035243816267289486879804116518500830416196779568764395861311487 rfl
  have hBridge14 : (rdn q11EdgeS005G007082F00AtanPositive.lo) = N3.frac (1063193050569) 1099511627776 := root129_rdn_cert (1063193050569 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1063193050571 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2036848304693065217711298267630386954002837861026805479531984143635903077374183658459660700425784309223867183041687816347599182981806995945012903213975117565908475801653446573 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28242380672848668877549868175686429673511271944944149439764281066893361193442069777023576247130162718551569982537724482152810526887026631531006127029272911087553719878811647 rfl
  have hInt17 : (2036848304693065217711298267630386954002837861026805479531984143635903077374183658459660700425784309223867183041687816347599182981806995945012903213975117565908475801653446573 : Int) * 1099511627776 ≤ (1063193050571 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2078184475508318624475937701732873624777897884683768042592733714302968736792966006290360728164589162408044011253547181212278494060390223798285901376734183088912446280121188352 rfl
  have hBridge18 : (rup q11EdgeS005G007082F00AtanPositive.hi) = N3.frac (1063193050571) 1099511627776 := root129_rup_cert (1063193050571 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082F00AtanValue.lo = N3.frac (1063193050569) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082F00AtanValue.hi = N3.frac (1063193050571) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1063193050569 : Int) * 1099511627776 = (1063193050569 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082F00AtanPositive.lo) = q11EdgeS005G007082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1063193050571 : Int) * 1099511627776 = (1063193050571 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082F00AtanPositive.hi) = q11EdgeS005G007082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082F00 : EV := ⟨⟨((167900639339 : Rat) / 274877906944), ((671602557361 : Rat) / 1099511627776)⟩, ⟨((1541721231633 : Rat) / 2199023255552), ((1541721231635 : Rat) / 2199023255552)⟩, ⟨((1063193050569 : Rat) / 1099511627776), ((1063193050571 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082F00AtU_exact : edge q11EdgeS005G007082F00U q11EdgeS005G007082Y = q11EdgeS005G007082F00 := by
  refine q11Edge082_exact q11EdgeS005G007082F00U q11EdgeS005G007082Y q11EdgeS005G007082F00LogArgument q11EdgeS005G007082F00AtanArgument q11EdgeS005G007082F00LogValue q11EdgeS005G007082F00AtanValue q11EdgeS005G007082F00
    q11EdgeS005G007082F00LogArgument_exact q11EdgeS005G007082F00AtanArgument_exact q11EdgeS005G007082F00LogValue_exact q11EdgeS005G007082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F00U = N3.frac (6478884426493822941) (3904186467964045000) := by simp only [q11EdgeS005G007082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 3904186467964045000 ≤ (6478884426493822941 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082F00LogValue.lo = N3.frac (1541721231633) (1099511627776) := by simp only [q11EdgeS005G007082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082F00LogValue.hi = N3.frac (1541721231635) (1099511627776) := by simp only [q11EdgeS005G007082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1541721231633 : Int) * (2199023255552 : Int) = (1541721231633 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.lo) = N3.frac (1541721231633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1541721231635 : Int) * (2199023255552 : Int) = (1541721231635 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.hi) = N3.frac (1541721231635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082F00AtanValue.lo = N3.frac (1063193050569) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082F00AtanValue.hi = N3.frac (1063193050571) (1099511627776) := by simp only [q11EdgeS005G007082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1541721231633 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-657302023919 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.lo) - (1 : Rat)) = N3.frac (-657302023919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6478884426493822941 : Int) * (-657302023919 : Int) * (8585396837064358389182627840000 : Int) = (-4258583846271679404070932925779 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.lo) - (1 : Rat))) = N3.frac (-4258583846271679404070932925779) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (1063193050569 : Int) * (13414682557913059983097856 : Int) = (14847979810683214909228125 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082F00AtanValue.lo) = N3.frac (14847979810683214909228125) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-4258583846271679404070932925779 : Int) * 13414682557913059983097856 + (14847979810683214909228125 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (5244123232565578137835067074221 : Int) * 8585396837064358389182627840000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F00AtanValue.lo)) = N3.frac (5244123232565578137835067074221) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1541721231635 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-657302023917 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.hi) - (1 : Rat)) = N3.frac (-657302023917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (6478884426493822941 : Int) * (-657302023917 : Int) * (8585396837064358389182627840000 : Int) = (-4258583846258721635217945279897 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.hi) - (1 : Rat))) = N3.frac (-4258583846258721635217945279897) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (1063193050571 : Int) * (13414682557913059983097856 : Int) = (14847979810711145828834375 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082F00AtanValue.hi) = N3.frac (14847979810711145828834375) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-4258583846258721635217945279897 : Int) * 13414682557913059983097856 + (14847979810711145828834375 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (5244123232596411695236054720103 : Int) * 8585396837064358389182627840000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F00AtanValue.hi)) = N3.frac (5244123232596411695236054720103) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt79 : (671602557356 : Int) * 8585396837064358389182627840000 ≤ (5244123232565578137835067074221 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5244123232565578137835067074221 : Int) * 1099511627776 < ((671602557356 : Int)+1) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F00AtanValue.lo))) = N3.frac (671602557356) 1099511627776 := root129_rdn_cert (671602557356 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt83 : ((671602557361 : Int)-1) * 8585396837064358389182627840000 < (5244123232596411695236054720103 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5244123232596411695236054720103 : Int) * 1099511627776 ≤ (671602557361 : Int) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F00AtanValue.hi))) = N3.frac (671602557361) 1099511627776 := root129_rup_cert (671602557361 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082F00.g.lo = N3.frac (167900639339) (274877906944) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (671602557356 : Int) * 274877906944 = (167900639339 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F00AtanValue.lo))) = q11EdgeS005G007082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082F00.g.hi = N3.frac (671602557361) (1099511627776) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (671602557361 : Int) * 1099511627776 = (671602557361 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F00AtanValue.hi))) = q11EdgeS005G007082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082F00.l.lo = N3.frac (1541721231633) (2199023255552) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1541721231633 : Int) * 2199023255552 = (1541721231633 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.lo) = q11EdgeS005G007082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082F00.l.hi = N3.frac (1541721231635) (2199023255552) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1541721231635 : Int) * 2199023255552 = (1541721231635 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F00LogValue.hi) = q11EdgeS005G007082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082F00.a.lo = N3.frac (1063193050569) (1099511627776) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1063193050569 : Int) * 1099511627776 = (1063193050569 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082F00AtanValue.lo = q11EdgeS005G007082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082F00.a.hi = N3.frac (1063193050571) (1099511627776) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1063193050571 : Int) * 1099511627776 = (1063193050571 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082F00AtanValue.hi = q11EdgeS005G007082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082F00_exact : edge (q11EdgeS005G007082X + frequencyEdge 0) q11EdgeS005G007082Y = q11EdgeS005G007082F00 := by
  rw [q11EdgeS005G007082F00U_exact]
  exact q11EdgeS005G007082F00AtU_exact

end Li2Lean.P0.Q11Data
end
