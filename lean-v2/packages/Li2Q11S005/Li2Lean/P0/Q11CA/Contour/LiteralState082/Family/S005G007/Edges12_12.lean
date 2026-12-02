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

def q11EdgeS005G007082F03U : Rat := ((18191443830385957941 : Rat) / 3904186467964045000)
def q11EdgeS005G007082F03LogArgument : Rat := ((350900117147387830078036871592220959481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082F03AtanArgument : Rat := ((18191443830385957941 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082F03U_exact : q11EdgeS005G007082X + frequencyEdge 3 = q11EdgeS005G007082F03U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 2 + (7 : Int) * 3904186467964045000) * (3904186467964045000 : Int) = (18191443830385957941 : Int) * 3904186467964045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X + frequencyEdge 3) = N3.frac (18191443830385957941) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082F03U = N3.frac (18191443830385957941) (3904186467964045000) := by simp only [q11EdgeS005G007082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (18191443830385957941 : Int) * 3904186467964045000 = (18191443830385957941 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X + frequencyEdge 3) = q11EdgeS005G007082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082F03LogArgument_exact : q11EdgeS005G007082F03U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082F03LogArgument := by
  have hBridge1 : q11EdgeS005G007082F03U = N3.frac (18191443830385957941) (3904186467964045000) := by simp only [q11EdgeS005G007082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18191443830385957941 : Int) * (18191443830385957941 : Int) * (15242671976633564975087412762025000000 : Int) = (330928628634087333309036871592220959481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F03U * q11EdgeS005G007082F03U) = N3.frac (330928628634087333309036871592220959481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03U ^ 2) = (q11EdgeS005G007082F03U * q11EdgeS005G007082F03U) := pow_two q11EdgeS005G007082F03U
  have hBridge8 : (q11EdgeS005G007082F03U ^ 2) = N3.frac (330928628634087333309036871592220959481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((330928628634087333309036871592220959481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (350900117147387830078036871592220959481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082F03U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (350900117147387830078036871592220959481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082F03LogArgument = N3.frac (350900117147387830078036871592220959481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (350900117147387830078036871592220959481 : Int) * 15242671976633564975087412762025000000 = (350900117147387830078036871592220959481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082F03U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082F03AtanArgument_exact : q11EdgeS005G007082F03U / q11EdgeS005G007082Y = q11EdgeS005G007082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G007082F03U = N3.frac (18191443830385957941) (3904186467964045000) := by simp only [q11EdgeS005G007082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (18191443830385957941 : Int) * 780837293592809 * (4468947137000000000 : Int) = (18191443830385957941 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F03U / q11EdgeS005G007082Y) = N3.frac (18191443830385957941) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082F03AtanArgument = N3.frac (18191443830385957941) (4468947137000000000) := by simp only [q11EdgeS005G007082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18191443830385957941 : Int) * 4468947137000000000 = (18191443830385957941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082F03U / q11EdgeS005G007082Y) = q11EdgeS005G007082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082F03LogK : Int := 5
def q11EdgeS005G007082F03LogDown : Rat := ((98874037939 : Rat) / 137438953472)
def q11EdgeS005G007082F03LogUp : Rat := ((790992303513 : Rat) / 1099511627776)
def q11EdgeS005G007082F03LogY : Rat := ((-38564915533 : Rat) / 236312991411)
theorem q11EdgeS005G007082F03LogK_exact : logRed q11EdgeS005G007082F03LogArgument = q11EdgeS005G007082F03LogK := by
  have hBridge1 : q11EdgeS005G007082F03LogArgument = N3.frac (350900117147387830078036871592220959481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (5694487011274620819537277159737878921 : Int) * 350900117147387830078036871592220959481 + (-131092249601231423288672443138945724017 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082F03LogArgument.num = (350900117147387830078036871592220959481 : Int) ∧ q11EdgeS005G007082F03LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (5694487011274620819537277159737878921) (-131092249601231423288672443138945724017) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 350900117147387830078036871592220959481 := by decide +kernel
  have hInt6 : (350900117147387830078036871592220959481 : Nat) < 2 ^ (128 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 350900117147387830078036871592220959481 = 128 := N3.log2 hInt5 hInt6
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
  have hInt21 : (350900117147387830078036871592220959481 : Int) * 1 * (487765503252274079202797208384800000000 : Int) = (350900117147387830078036871592220959481 : Int) * 15242671976633564975087412762025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F03LogArgument / pow2z (5 : Int)) = N3.frac (350900117147387830078036871592220959481) (487765503252274079202797208384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (350900117147387830078036871592220959481 : Int) * 3 ≤ (4 : Int) * 487765503252274079202797208384800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (487765503252274079202797208384800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 487765503252274079202797208384800000000 ≤ (350900117147387830078036871592220959481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 123 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 350900117147387830078036871592220959481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G007082F03LogDown_exact : rdn (q11EdgeS005G007082F03LogArgument / pow2z q11EdgeS005G007082F03LogK) = q11EdgeS005G007082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F03LogArgument = N3.frac (350900117147387830078036871592220959481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (487765503252274079202797208384800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (350900117147387830078036871592220959481 : Int) * 1 * (487765503252274079202797208384800000000 : Int) = (350900117147387830078036871592220959481 : Int) * 15242671976633564975087412762025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F03LogArgument / pow2z q11EdgeS005G007082F03LogK) = N3.frac (350900117147387830078036871592220959481) (487765503252274079202797208384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (487765503252274079202797208384800000000 : Nat) := by decide +kernel
  have hInt17 : (790992303512 : Int) * 487765503252274079202797208384800000000 ≤ (350900117147387830078036871592220959481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (350900117147387830078036871592220959481 : Int) * 1099511627776 < ((790992303512 : Int)+1) * 487765503252274079202797208384800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082F03LogArgument / pow2z q11EdgeS005G007082F03LogK)) = N3.frac (790992303512) 1099511627776 := root129_rdn_cert (790992303512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082F03LogDown = N3.frac (98874037939) (137438953472) := by simp only [q11EdgeS005G007082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (790992303512 : Int) * 137438953472 = (98874037939 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082F03LogArgument / pow2z q11EdgeS005G007082F03LogK)) = q11EdgeS005G007082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082F03LogUp_exact : rup (q11EdgeS005G007082F03LogArgument / pow2z q11EdgeS005G007082F03LogK) = q11EdgeS005G007082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F03LogArgument = N3.frac (350900117147387830078036871592220959481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (487765503252274079202797208384800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (350900117147387830078036871592220959481 : Int) * 1 * (487765503252274079202797208384800000000 : Int) = (350900117147387830078036871592220959481 : Int) * 15242671976633564975087412762025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F03LogArgument / pow2z q11EdgeS005G007082F03LogK) = N3.frac (350900117147387830078036871592220959481) (487765503252274079202797208384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (487765503252274079202797208384800000000 : Nat) := by decide +kernel
  have hInt17 : ((790992303513 : Int)-1) * 487765503252274079202797208384800000000 < (350900117147387830078036871592220959481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (350900117147387830078036871592220959481 : Int) * 1099511627776 ≤ (790992303513 : Int) * 487765503252274079202797208384800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082F03LogArgument / pow2z q11EdgeS005G007082F03LogK)) = N3.frac (790992303513) 1099511627776 := root129_rup_cert (790992303513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082F03LogUp = N3.frac (790992303513) (1099511627776) := by simp only [q11EdgeS005G007082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (790992303513 : Int) * 1099511627776 = (790992303513 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082F03LogArgument / pow2z q11EdgeS005G007082F03LogK)) = q11EdgeS005G007082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082F03LogY_exact : logCoordinate q11EdgeS005G007082F03LogDown = q11EdgeS005G007082F03LogY := by
  have hBridge1 : q11EdgeS005G007082F03LogDown = N3.frac (98874037939) (137438953472) := by simp only [q11EdgeS005G007082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((98874037939 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-38564915533 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082F03LogDown - (1 : Rat)) = N3.frac (-38564915533) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((98874037939 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (236312991411 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082F03LogDown + (1 : Rat)) = N3.frac (236312991411) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-38564915533 : Int) * 137438953472 * (236312991411 : Int) = (-38564915533 : Int) * 137438953472 * (236312991411 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082F03LogDown - (1 : Rat)) / (q11EdgeS005G007082F03LogDown + (1 : Rat))) = N3.frac (-38564915533) (236312991411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082F03LogDown = ((q11EdgeS005G007082F03LogDown - (1 : Rat)) / (q11EdgeS005G007082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082F03LogDown = N3.frac (-38564915533) (236312991411) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-38564915533 : Int) * 236312991411 = (-38564915533 : Int) * 236312991411 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082F03LogDown = q11EdgeS005G007082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082F03LogH0 : Rat := ((10046576044193340179111864428643632226903823172198088021436420460353237339133718384443103784512437773938245326830012 : Rat) / 9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685)
def q11EdgeS005G007082F03LogH1 : Rat := ((60400222730097189857540988670128206855117739559806050803106771589533360805440398483006028543 : Rat) / 178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485)
def q11EdgeS005G007082F03LogH2 : Rat := ((650957467924144587174923398725040249122629593579966314795106730404832 : Rat) / 3192765498067415725797775565928393109826780836665519778647930373899285)
def q11EdgeS005G007082F03LogH3 : Rat := ((1668091539076649505450082929737791878462330955 : Rat) / 11434622242904853817152847655400168467189690217)
def q11EdgeS005G007082F03LogH4 : Rat := ((23246940866532436279516 : Rat) / 204760709668589652493377)
def q11EdgeS005G007082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082F03LogP1 : Rat := ((1487252710067424674089 : Rat) / 55843829909615359770921)
def q11EdgeS005G007082F03LogP2 : Rat := ((2211920623602899158524010149056007867979921 : Rat) / 3118533338974051041041685724200045945597188241)
def q11EdgeS005G007082F03LogP3 : Rat := ((3289684941907439764528716810970065374015889374341875912220966969 : Rat) / 174150845349131766861696849050639624172369863818119260653523474939961)
def q11EdgeS005G007082F03LogP4 : Rat := ((4892592845119838294020695974065535090043327132828204647106834345712114260037259166241 : Rat) / 9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081)
def q11EdgeS005G007082F03LogP5 : Rat := ((7276521968160971255576435234637783963739355395488841926664385551339592375594209254566409359390627296229449 : Rat) / 543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601)
def q11EdgeS005G007082F03LogP6 : Rat := ((10822027017012555338292858236451468337989766873314218561477007539456037925580338167447521031427882180981093124146327857389046961 : Rat) / 30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521)
theorem q11EdgeS005G007082F03LogH6_exact : hsum (q11EdgeS005G007082F03LogY ^ 2) 6 0 = q11EdgeS005G007082F03LogH6 := by
  have hBridge1 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge8 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082F03LogH5_exact : hsum (q11EdgeS005G007082F03LogY ^ 2) 5 1 = q11EdgeS005G007082F03LogH5 := by
  have hBridge1 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge8 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1487252710067424674089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55843829909615359770921 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH6)) = q11EdgeS005G007082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 5 0 q11EdgeS005G007082F03LogH6 q11EdgeS005G007082F03LogH5 q11EdgeS005G007082F03LogH6_exact hBridge32
theorem q11EdgeS005G007082F03LogH4_exact : hsum (q11EdgeS005G007082F03LogY ^ 2) 4 2 = q11EdgeS005G007082F03LogH4 := by
  have hBridge1 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge8 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F03LogH4 = N3.frac (23246940866532436279516) (204760709668589652493377) := by simp only [q11EdgeS005G007082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (614282129005768957480131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1487252710067424674089 : Int) * (1 : Int) * (614282129005768957480131 : Int) = (1487252710067424674089 : Int) * 55843829909615359770921 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH5) = N3.frac (1487252710067424674089) (614282129005768957480131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (614282129005768957480131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (204760709668589652493377 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 614282129005768957480131 + (1487252710067424674089 : Int) * 9) * (204760709668589652493377 : Int) = (23246940866532436279516 : Int) * 9 * 614282129005768957480131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH5)) = N3.frac (23246940866532436279516) (204760709668589652493377) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204760709668589652493377 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (204760709668589652493377 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23246940866532436279516 : Int) * 204760709668589652493377 = (23246940866532436279516 : Int) * 204760709668589652493377 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH5)) = q11EdgeS005G007082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 4 1 q11EdgeS005G007082F03LogH5 q11EdgeS005G007082F03LogH4 q11EdgeS005G007082F03LogH5_exact hBridge32
theorem q11EdgeS005G007082F03LogH3_exact : hsum (q11EdgeS005G007082F03LogY ^ 2) 3 3 = q11EdgeS005G007082F03LogH3 := by
  have hBridge1 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge8 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F03LogH3 = N3.frac (1668091539076649505450082929737791878462330955) (11434622242904853817152847655400168467189690217) := by simp only [q11EdgeS005G007082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F03LogH4 = N3.frac (23246940866532436279516) (204760709668589652493377) := by simp only [q11EdgeS005G007082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (204760709668589652493377 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11434622242904853817152847655400168467189690217 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1487252710067424674089 : Int) * (23246940866532436279516 : Int) * (11434622242904853817152847655400168467189690217 : Int) = (34574075804527531571104693252053526006660924 : Int) * 55843829909615359770921 * 204760709668589652493377 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH4) = N3.frac (34574075804527531571104693252053526006660924) (11434622242904853817152847655400168467189690217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11434622242904853817152847655400168467189690217 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11434622242904853817152847655400168467189690217 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11434622242904853817152847655400168467189690217 + (34574075804527531571104693252053526006660924 : Int) * 7) * (11434622242904853817152847655400168467189690217 : Int) = (1668091539076649505450082929737791878462330955 : Int) * 7 * 11434622242904853817152847655400168467189690217 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH4)) = N3.frac (1668091539076649505450082929737791878462330955) (11434622242904853817152847655400168467189690217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11434622242904853817152847655400168467189690217 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11434622242904853817152847655400168467189690217 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1668091539076649505450082929737791878462330955 : Int) * 11434622242904853817152847655400168467189690217 = (1668091539076649505450082929737791878462330955 : Int) * 11434622242904853817152847655400168467189690217 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH4)) = q11EdgeS005G007082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 3 2 q11EdgeS005G007082F03LogH4 q11EdgeS005G007082F03LogH3 q11EdgeS005G007082F03LogH4_exact hBridge32
theorem q11EdgeS005G007082F03LogH2_exact : hsum (q11EdgeS005G007082F03LogY ^ 2) 2 4 = q11EdgeS005G007082F03LogH2 := by
  have hBridge1 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge8 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F03LogH2 = N3.frac (650957467924144587174923398725040249122629593579966314795106730404832) (3192765498067415725797775565928393109826780836665519778647930373899285) := by simp only [q11EdgeS005G007082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F03LogH3 = N3.frac (1668091539076649505450082929737791878462330955) (11434622242904853817152847655400168467189690217) := by simp only [q11EdgeS005G007082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11434622242904853817152847655400168467189690217 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (638553099613483145159555113185678621965356167333103955729586074779857 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1487252710067424674089 : Int) * (1668091539076649505450082929737791878462330955 : Int) * (638553099613483145159555113185678621965356167333103955729586074779857 : Int) = (2480873662132288403073657107872325431454685249372471813104131124995 : Int) * 55843829909615359770921 * 11434622242904853817152847655400168467189690217 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH3) = N3.frac (2480873662132288403073657107872325431454685249372471813104131124995) (638553099613483145159555113185678621965356167333103955729586074779857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (638553099613483145159555113185678621965356167333103955729586074779857 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3192765498067415725797775565928393109826780836665519778647930373899285 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 638553099613483145159555113185678621965356167333103955729586074779857 + (2480873662132288403073657107872325431454685249372471813104131124995 : Int) * 5) * (3192765498067415725797775565928393109826780836665519778647930373899285 : Int) = (650957467924144587174923398725040249122629593579966314795106730404832 : Int) * 5 * 638553099613483145159555113185678621965356167333103955729586074779857 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH3)) = N3.frac (650957467924144587174923398725040249122629593579966314795106730404832) (3192765498067415725797775565928393109826780836665519778647930373899285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3192765498067415725797775565928393109826780836665519778647930373899285 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3192765498067415725797775565928393109826780836665519778647930373899285 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (650957467924144587174923398725040249122629593579966314795106730404832 : Int) * 3192765498067415725797775565928393109826780836665519778647930373899285 = (650957467924144587174923398725040249122629593579966314795106730404832 : Int) * 3192765498067415725797775565928393109826780836665519778647930373899285 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH3)) = q11EdgeS005G007082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 2 3 q11EdgeS005G007082F03LogH3 q11EdgeS005G007082F03LogH2 q11EdgeS005G007082F03LogH3_exact hBridge32
theorem q11EdgeS005G007082F03LogH1_exact : hsum (q11EdgeS005G007082F03LogY ^ 2) 1 5 = q11EdgeS005G007082F03LogH1 := by
  have hBridge1 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge8 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F03LogH1 = N3.frac (60400222730097189857540988670128206855117739559806050803106771589533360805440398483006028543) (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485) := by simp only [q11EdgeS005G007082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F03LogH2 = N3.frac (650957467924144587174923398725040249122629593579966314795106730404832) (3192765498067415725797775565928393109826780836665519778647930373899285) := by simp only [q11EdgeS005G007082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3192765498067415725797775565928393109826780836665519778647930373899285 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1487252710067424674089 : Int) * (650957467924144587174923398725040249122629593579966314795106730404832 : Int) * (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 : Int) = (968138258308812706828322188960609314759282022298504171929531335068484239204236184630798048 : Int) * 55843829909615359770921 * 3192765498067415725797775565928393109826780836665519778647930373899285 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH2) = N3.frac (968138258308812706828322188960609314759282022298504171929531335068484239204236184630798048) (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 + (968138258308812706828322188960609314759282022298504171929531335068484239204236184630798048 : Int) * 3) * (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 : Int) = (60400222730097189857540988670128206855117739559806050803106771589533360805440398483006028543 : Int) * 3 * 178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH2)) = N3.frac (60400222730097189857540988670128206855117739559806050803106771589533360805440398483006028543) (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60400222730097189857540988670128206855117739559806050803106771589533360805440398483006028543 : Int) * 178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 = (60400222730097189857540988670128206855117739559806050803106771589533360805440398483006028543 : Int) * 178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH2)) = q11EdgeS005G007082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 1 4 q11EdgeS005G007082F03LogH2 q11EdgeS005G007082F03LogH1 q11EdgeS005G007082F03LogH2_exact hBridge32
theorem q11EdgeS005G007082F03LogH0_exact : hsum (q11EdgeS005G007082F03LogY ^ 2) 0 6 = q11EdgeS005G007082F03LogH0 := by
  have hBridge1 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge8 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F03LogH0 = N3.frac (10046576044193340179111864428643632226903823172198088021436420460353237339133718384443103784512437773938245326830012) (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685) := by simp only [q11EdgeS005G007082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F03LogH1 = N3.frac (60400222730097189857540988670128206855117739559806050803106771589533360805440398483006028543) (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485) := by simp only [q11EdgeS005G007082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1487252710067424674089 : Int) * (60400222730097189857540988670128206855117739559806050803106771589533360805440398483006028543 : Int) * (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 : Int) = (89830394944013109511492162173166929192756671406448045362860527765334149276392266723230270302745073009534006522327 : Int) * 55843829909615359770921 * 178296253415365131452137999443502792621075372612522639893531720763394629698708486895125691485 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH1) = N3.frac (89830394944013109511492162173166929192756671406448045362860527765334149276392266723230270302745073009534006522327) (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 + (89830394944013109511492162173166929192756671406448045362860527765334149276392266723230270302745073009534006522327 : Int) * 1) * (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 : Int) = (10046576044193340179111864428643632226903823172198088021436420460353237339133718384443103784512437773938245326830012 : Int) * 1 * 9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH1)) = N3.frac (10046576044193340179111864428643632226903823172198088021436420460353237339133718384443103784512437773938245326830012) (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10046576044193340179111864428643632226903823172198088021436420460353237339133718384443103784512437773938245326830012 : Int) * 9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 = (10046576044193340179111864428643632226903823172198088021436420460353237339133718384443103784512437773938245326830012 : Int) * 9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082F03LogY ^ 2) * q11EdgeS005G007082F03LogH1)) = q11EdgeS005G007082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 0 5 q11EdgeS005G007082F03LogH1 q11EdgeS005G007082F03LogH0 q11EdgeS005G007082F03LogH1_exact hBridge32
theorem q11EdgeS005G007082F03LogP0_exact : (q11EdgeS005G007082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082F03LogP0 := by
  have hBridge1 : q11EdgeS005G007082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082F03LogP1_exact : (q11EdgeS005G007082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082F03LogP1 := by
  have hBridge1 : q11EdgeS005G007082F03LogP1 = N3.frac (1487252710067424674089) (55843829909615359770921) := by simp only [q11EdgeS005G007082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge10 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1487252710067424674089 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 1 * 55843829909615359770921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F03LogP0 * (q11EdgeS005G007082F03LogY ^ 2)) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1487252710067424674089 : Int) * 55843829909615359770921 = (1487252710067424674089 : Int) * 55843829909615359770921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F03LogP0 * (q11EdgeS005G007082F03LogY ^ 2)) = q11EdgeS005G007082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 0 q11EdgeS005G007082F03LogP0 q11EdgeS005G007082F03LogP1 q11EdgeS005G007082F03LogP0_exact hBridge19
theorem q11EdgeS005G007082F03LogP2_exact : (q11EdgeS005G007082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082F03LogP2 := by
  have hBridge1 : q11EdgeS005G007082F03LogP2 = N3.frac (2211920623602899158524010149056007867979921) (3118533338974051041041685724200045945597188241) := by simp only [q11EdgeS005G007082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F03LogP1 = N3.frac (1487252710067424674089) (55843829909615359770921) := by simp only [q11EdgeS005G007082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge10 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge9.trans hBridge8
  have hInt11 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3118533338974051041041685724200045945597188241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1487252710067424674089 : Int) * (1487252710067424674089 : Int) * (3118533338974051041041685724200045945597188241 : Int) = (2211920623602899158524010149056007867979921 : Int) * 55843829909615359770921 * 55843829909615359770921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F03LogP1 * (q11EdgeS005G007082F03LogY ^ 2)) = N3.frac (2211920623602899158524010149056007867979921) (3118533338974051041041685724200045945597188241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3118533338974051041041685724200045945597188241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3118533338974051041041685724200045945597188241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2211920623602899158524010149056007867979921 : Int) * 3118533338974051041041685724200045945597188241 = (2211920623602899158524010149056007867979921 : Int) * 3118533338974051041041685724200045945597188241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F03LogP1 * (q11EdgeS005G007082F03LogY ^ 2)) = q11EdgeS005G007082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 1 q11EdgeS005G007082F03LogP1 q11EdgeS005G007082F03LogP2 q11EdgeS005G007082F03LogP1_exact hBridge19
theorem q11EdgeS005G007082F03LogP3_exact : (q11EdgeS005G007082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082F03LogP3 := by
  have hBridge1 : q11EdgeS005G007082F03LogP3 = N3.frac (3289684941907439764528716810970065374015889374341875912220966969) (174150845349131766861696849050639624172369863818119260653523474939961) := by simp only [q11EdgeS005G007082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F03LogP2 = N3.frac (2211920623602899158524010149056007867979921) (3118533338974051041041685724200045945597188241) := by simp only [q11EdgeS005G007082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge10 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge9.trans hBridge8
  have hInt11 : (3118533338974051041041685724200045945597188241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (174150845349131766861696849050639624172369863818119260653523474939961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2211920623602899158524010149056007867979921 : Int) * (1487252710067424674089 : Int) * (174150845349131766861696849050639624172369863818119260653523474939961 : Int) = (3289684941907439764528716810970065374015889374341875912220966969 : Int) * 3118533338974051041041685724200045945597188241 * 55843829909615359770921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F03LogP2 * (q11EdgeS005G007082F03LogY ^ 2)) = N3.frac (3289684941907439764528716810970065374015889374341875912220966969) (174150845349131766861696849050639624172369863818119260653523474939961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (174150845349131766861696849050639624172369863818119260653523474939961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (174150845349131766861696849050639624172369863818119260653523474939961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3289684941907439764528716810970065374015889374341875912220966969 : Int) * 174150845349131766861696849050639624172369863818119260653523474939961 = (3289684941907439764528716810970065374015889374341875912220966969 : Int) * 174150845349131766861696849050639624172369863818119260653523474939961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F03LogP2 * (q11EdgeS005G007082F03LogY ^ 2)) = q11EdgeS005G007082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 2 q11EdgeS005G007082F03LogP2 q11EdgeS005G007082F03LogP3 q11EdgeS005G007082F03LogP2_exact hBridge19
theorem q11EdgeS005G007082F03LogP4_exact : (q11EdgeS005G007082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082F03LogP4 := by
  have hBridge1 : q11EdgeS005G007082F03LogP4 = N3.frac (4892592845119838294020695974065535090043327132828204647106834345712114260037259166241) (9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081) := by simp only [q11EdgeS005G007082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F03LogP3 = N3.frac (3289684941907439764528716810970065374015889374341875912220966969) (174150845349131766861696849050639624172369863818119260653523474939961) := by simp only [q11EdgeS005G007082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge10 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge9.trans hBridge8
  have hInt11 : (174150845349131766861696849050639624172369863818119260653523474939961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3289684941907439764528716810970065374015889374341875912220966969 : Int) * (1487252710067424674089 : Int) * (9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081 : Int) = (4892592845119838294020695974065535090043327132828204647106834345712114260037259166241 : Int) * 174150845349131766861696849050639624172369863818119260653523474939961 * 55843829909615359770921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F03LogP3 * (q11EdgeS005G007082F03LogY ^ 2)) = N3.frac (4892592845119838294020695974065535090043327132828204647106834345712114260037259166241) (9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4892592845119838294020695974065535090043327132828204647106834345712114260037259166241 : Int) * 9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081 = (4892592845119838294020695974065535090043327132828204647106834345712114260037259166241 : Int) * 9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F03LogP3 * (q11EdgeS005G007082F03LogY ^ 2)) = q11EdgeS005G007082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 3 q11EdgeS005G007082F03LogP3 q11EdgeS005G007082F03LogP4 q11EdgeS005G007082F03LogP3_exact hBridge19
theorem q11EdgeS005G007082F03LogP5_exact : (q11EdgeS005G007082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082F03LogP5 := by
  have hBridge1 : q11EdgeS005G007082F03LogP5 = N3.frac (7276521968160971255576435234637783963739355395488841926664385551339592375594209254566409359390627296229449) (543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601) := by simp only [q11EdgeS005G007082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F03LogP4 = N3.frac (4892592845119838294020695974065535090043327132828204647106834345712114260037259166241) (9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081) := by simp only [q11EdgeS005G007082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge10 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge9.trans hBridge8
  have hInt11 : (9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4892592845119838294020695974065535090043327132828204647106834345712114260037259166241 : Int) * (1487252710067424674089 : Int) * (543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601 : Int) = (7276521968160971255576435234637783963739355395488841926664385551339592375594209254566409359390627296229449 : Int) * 9725250186292643533752981787827425052058656687955780357829002950730616165384099285188674081 * 55843829909615359770921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F03LogP4 * (q11EdgeS005G007082F03LogY ^ 2)) = N3.frac (7276521968160971255576435234637783963739355395488841926664385551339592375594209254566409359390627296229449) (543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7276521968160971255576435234637783963739355395488841926664385551339592375594209254566409359390627296229449 : Int) * 543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601 = (7276521968160971255576435234637783963739355395488841926664385551339592375594209254566409359390627296229449 : Int) * 543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F03LogP4 * (q11EdgeS005G007082F03LogY ^ 2)) = q11EdgeS005G007082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 4 q11EdgeS005G007082F03LogP4 q11EdgeS005G007082F03LogP5 q11EdgeS005G007082F03LogP4_exact hBridge19
theorem q11EdgeS005G007082F03LogP6_exact : (q11EdgeS005G007082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082F03LogP6 := by
  have hBridge1 : q11EdgeS005G007082F03LogP6 = N3.frac (10822027017012555338292858236451468337989766873314218561477007539456037925580338167447521031427882180981093124146327857389046961) (30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521) := by simp only [q11EdgeS005G007082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F03LogP5 = N3.frac (7276521968160971255576435234637783963739355395488841926664385551339592375594209254566409359390627296229449) (543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601) := by simp only [q11EdgeS005G007082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge10 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge9.trans hBridge8
  have hInt11 : (543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7276521968160971255576435234637783963739355395488841926664385551339592375594209254566409359390627296229449 : Int) * (1487252710067424674089 : Int) * (30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521 : Int) = (10822027017012555338292858236451468337989766873314218561477007539456037925580338167447521031427882180981093124146327857389046961 : Int) * 543095217231781476523656669080207198056967263679543998694921450868431083083126879148356737138710510959747890198601 * 55843829909615359770921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F03LogP5 * (q11EdgeS005G007082F03LogY ^ 2)) = N3.frac (10822027017012555338292858236451468337989766873314218561477007539456037925580338167447521031427882180981093124146327857389046961) (30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10822027017012555338292858236451468337989766873314218561477007539456037925580338167447521031427882180981093124146327857389046961 : Int) * 30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521 = (10822027017012555338292858236451468337989766873314218561477007539456037925580338167447521031427882180981093124146327857389046961 : Int) * 30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F03LogP5 * (q11EdgeS005G007082F03LogY ^ 2)) = q11EdgeS005G007082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03LogY ^ 2) 5 q11EdgeS005G007082F03LogP5 q11EdgeS005G007082F03LogP6 q11EdgeS005G007082F03LogP5_exact hBridge19
def q11EdgeS005G007082F03LogPositive : QI := ⟨((215531956149 : Rat) / 68719476736), ((1724255649325 : Rat) / 549755813888)⟩
theorem q11EdgeS005G007082F03LogPositive_exact : logPos q11EdgeS005G007082F03LogArgument q11EdgeS005G007082F03LogK = q11EdgeS005G007082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082F03LogArgument q11EdgeS005G007082F03LogK q11EdgeS005G007082F03LogDown q11EdgeS005G007082F03LogUp q11EdgeS005G007082F03LogY q11EdgeS005G007082F03LogH0 q11EdgeS005G007082F03LogP6 q11EdgeS005G007082F03LogPositive
    q11EdgeS005G007082F03LogDown_exact q11EdgeS005G007082F03LogUp_exact q11EdgeS005G007082F03LogY_exact q11EdgeS005G007082F03LogH0_exact q11EdgeS005G007082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F03LogDown = N3.frac (98874037939) (137438953472) := by simp only [q11EdgeS005G007082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082F03LogUp = N3.frac (790992303513) (1099511627776) := by simp only [q11EdgeS005G007082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082F03LogY = N3.frac (-38564915533) (236312991411) := by simp only [q11EdgeS005G007082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082F03LogH0 = N3.frac (10046576044193340179111864428643632226903823172198088021436420460353237339133718384443103784512437773938245326830012) (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685) := by simp only [q11EdgeS005G007082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082F03LogP6 = N3.frac (10822027017012555338292858236451468337989766873314218561477007539456037925580338167447521031427882180981093124146327857389046961) (30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521) := by simp only [q11EdgeS005G007082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (98874037939 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (236312991411 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-38564915533 : Int) * 1 < (0 : Int) * 236312991411 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G007082F03LogY) = N3.frac (38564915533) (236312991411) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-38564915533) (236312991411))
  have hInt18 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-38564915533 : Int) * (10046576044193340179111864428643632226903823172198088021436420460353237339133718384443103784512437773938245326830012 : Int) * (2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535 : Int) = (-387445356540177439128584142648788982588862630750587378490794648383395573326793524888257518694074796339846979787431391429376396 : Int) * 236312991411 * 9956745649249327069600372266470465297711066500791639976073559932587903189857326117719873514209692700928711320307685 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogH0) = N3.frac (-387445356540177439128584142648788982588862630750587378490794648383395573326793524888257518694074796339846979787431391429376396) (2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-387445356540177439128584142648788982588862630750587378490794648383395573326793524888257518694074796339846979787431391429376396 : Int) * (2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535 : Int) = (-774890713080354878257168285297577965177725261501174756981589296766791146653587049776515037388149592679693959574862782858752792 : Int) * 1 * 2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogH0)) = N3.frac (-774890713080354878257168285297577965177725261501174756981589296766791146653587049776515037388149592679693959574862782858752792) (2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7167022562162140279247810021388468426946738461806082742441722450514331808427259021660288985111393468963851655288464539701517208486689335199913416131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38564915533 : Int) * (10822027017012555338292858236451468337989766873314218561477007539456037925580338167447521031427882180981093124146327857389046961 : Int) * (7167022562162140279247810021388468426946738461806082742441722450514331808427259021660288985111393468963851655288464539701517208486689335199913416131 : Int) = (417350557806933150621752318305894218108399254487724350591261563480726267366850281433189658787257314690611675402710216552333465970335345213 : Int) * 236312991411 * 30328516935817209552507999423982918754093205370473159197486751883002812928355271454823541280381483566965905438797807795321833172554681521 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) = N3.frac (417350557806933150621752318305894218108399254487724350591261563480726267366850281433189658787257314690611675402710216552333465970335345213) (7167022562162140279247810021388468426946738461806082742441722450514331808427259021660288985111393468963851655288464539701517208486689335199913416131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (236312991411 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-38564915533 : Int) * (-38564915533 : Int) * (55843829909615359770921 : Int) = (1487252710067424674089 : Int) * 236312991411 * 236312991411 := by decide +kernel
  have hBridge37 : (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) = N3.frac (1487252710067424674089) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G007082F03LogY ^ 2) = (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogY) := pow_two q11EdgeS005G007082F03LogY
  have hBridge39 : (q11EdgeS005G007082F03LogY ^ 2) = N3.frac (1487252710067424674089) (55843829909615359770921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 55843829909615359770921 - (1487252710067424674089 : Int) * 1) * (55843829909615359770921 : Int) = (54356577199547935096832 : Int) * 1 * 55843829909615359770921 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2)) = N3.frac (54356577199547935096832) (55843829909615359770921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7167022562162140279247810021388468426946738461806082742441722450514331808427259021660288985111393468963851655288464539701517208486689335199913416131 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (55843829909615359770921 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6976147872049693462029073367811723085492277094638431606412334725141129882467377732422045902873172690713381587903952587620969744511202358092105777152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (54356577199547935096832 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (417350557806933150621752318305894218108399254487724350591261563480726267366850281433189658787257314690611675402710216552333465970335345213 : Int) * 55843829909615359770921 * (6976147872049693462029073367811723085492277094638431606412334725141129882467377732422045902873172690713381587903952587620969744511202358092105777152 : Int) = (417350557806933150621752318305894218108399254487724350591261563480726267366850281433189658787257314690611675402710216552333465970335345213 : Int) * 7167022562162140279247810021388468426946738461806082742441722450514331808427259021660288985111393468963851655288464539701517208486689335199913416131 * (54356577199547935096832 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) / ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2))) = N3.frac (417350557806933150621752318305894218108399254487724350591261563480726267366850281433189658787257314690611675402710216552333465970335345213) (6976147872049693462029073367811723085492277094638431606412334725141129882467377732422045902873172690713381587903952587620969744511202358092105777152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6976147872049693462029073367811723085492277094638431606412334725141129882467377732422045902873172690713381587903952587620969744511202358092105777152 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3488073936024846731014536683905861542746138547319215803206167362570564941233688866211022951436586345356690793951976293810484872255601179046052888576 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (417350557806933150621752318305894218108399254487724350591261563480726267366850281433189658787257314690611675402710216552333465970335345213 : Int) * (3488073936024846731014536683905861542746138547319215803206167362570564941233688866211022951436586345356690793951976293810484872255601179046052888576 : Int) = (417350557806933150621752318305894218108399254487724350591261563480726267366850281433189658787257314690611675402710216552333465970335345213 : Int) * 1 * 6976147872049693462029073367811723085492277094638431606412334725141129882467377732422045902873172690713381587903952587620969744511202358092105777152 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) / ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2)))) = N3.frac (417350557806933150621752318305894218108399254487724350591261563480726267366850281433189658787257314690611675402710216552333465970335345213) (3488073936024846731014536683905861542746138547319215803206167362570564941233688866211022951436586345356690793951976293810484872255601179046052888576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G007082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G007082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G007082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G007082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((790992303513 : Int) * 137438953472 - (98874037939 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G007082F03LogUp - q11EdgeS005G007082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (790992303512 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (98874037939 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (790992303512 : Int) = (1 : Int) * 1099511627776 * (98874037939 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082F03LogUp - q11EdgeS005G007082F03LogDown) / q11EdgeS005G007082F03LogDown) = N3.frac (1) (790992303512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3488073936024846731014536683905861542746138547319215803206167362570564941233688866211022951436586345356690793951976293810484872255601179046052888576 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-774890713080354878257168285297577965177725261501174756981589296766791146653587049776515037388149592679693959574862782858752792 : Int) * 3488073936024846731014536683905861542746138547319215803206167362570564941233688866211022951436586345356690793951976293810484872255601179046052888576 - (417350557806933150621752318305894218108399254487724350591261563480726267366850281433189658787257314690611675402710216552333465970335345213 : Int) * 2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535) * (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 : Int) = (-63180610323101868951693197665386905148384689070390651080289781597866383884365846914537788768604572183136607069122537463739383885903760591663349519131 : Int) * 2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535 * 3488073936024846731014536683905861542746138547319215803206167362570564941233688866211022951436586345356690793951976293810484872255601179046052888576 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) / ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2))))) = N3.frac (-63180610323101868951693197665386905148384689070390651080289781597866383884365846914537788768604572183136607069122537463739383885903760591663349519131) (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G007082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-63180610323101868951693197665386905148384689070390651080289781597866383884365846914537788768604572183136607069122537463739383885903760591663349519131 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680) * (3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000 : Int) = (11476521656426770406704677425945620106639439653857477959154509705807793089927775756748785211009055338111268128703827899029200774863601269098254536433395333256046481 : Int) * 191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) / ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2))))) + ((q11EdgeS005G007082F03LogK : Rat) * L2.lo)) = N3.frac (11476521656426770406704677425945620106639439653857477959154509705807793089927775756748785211009055338111268128703827899029200774863601269098254536433395333256046481) (3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3488073936024846731014536683905861542746138547319215803206167362570564941233688866211022951436586345356690793951976293810484872255601179046052888576 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-774890713080354878257168285297577965177725261501174756981589296766791146653587049776515037388149592679693959574862782858752792 : Int) * 3488073936024846731014536683905861542746138547319215803206167362570564941233688866211022951436586345356690793951976293810484872255601179046052888576 + (417350557806933150621752318305894218108399254487724350591261563480726267366850281433189658787257314690611675402710216552333465970335345213 : Int) * 2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535) * (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 : Int) = (-63180610277193307592930551096994150134736325078466733086640103032827611901485957504184257810953709716538302453155253169441260065147079334926461545701 : Int) * 2352908349092567846396002570608837669183168815961224642366475413853838905507253809172162444667441497687515949959168435282293535 * 3488073936024846731014536683905861542746138547319215803206167362570564941233688866211022951436586345356690793951976293810484872255601179046052888576 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) / ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2))))) = N3.frac (-63180610277193307592930551096994150134736325078466733086640103032827611901485957504184257810953709716538302453155253169441260065147079334926461545701) (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (790992303512 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-63180610277193307592930551096994150134736325078466733086640103032827611901485957504184257810953709716538302453155253169441260065147079334926461545701 : Int) * 790992303512 + (1 : Int) * 191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680) * (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 : Int) = (-63180610276950771647094440772747782554594799752121583236283290969393852510702990222027311665325729015735596753269785794259988041989648696669727993061 : Int) * 191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 * 790992303512 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) / ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2))))) + ((q11EdgeS005G007082F03LogUp - q11EdgeS005G007082F03LogDown) / q11EdgeS005G007082F03LogDown)) = N3.frac (-63180610276950771647094440772747782554594799752121583236283290969393852510702990222027311665325729015735596753269785794259988041989648696669727993061) (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G007082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-63180610276950771647094440772747782554594799752121583236283290969393852510702990222027311665325729015735596753269785794259988041989648696669727993061 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680) * (3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000 : Int) = (11476521657307032730190204030122064264141020596132395175803787940842455636458395429852449274693864214255849763749791432706349323223489448415566869844426871727986799 : Int) * 191844066481366570205799517614822384851037620102556869176339204941381071767852887641606262329012248994617993667358696159576667974058064847532908871680 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) / ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2))))) + ((q11EdgeS005G007082F03LogUp - q11EdgeS005G007082F03LogDown) / q11EdgeS005G007082F03LogDown)) + ((q11EdgeS005G007082F03LogK : Rat) * L2.hi)) = N3.frac (11476521657307032730190204030122064264141020596132395175803787940842455636458395429852449274693864214255849763749791432706349323223489448415566869844426871727986799) (3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3448511298384 : Int) * 3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000 ≤ (11476521656426770406704677425945620106639439653857477959154509705807793089927775756748785211009055338111268128703827899029200774863601269098254536433395333256046481 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (11476521656426770406704677425945620106639439653857477959154509705807793089927775756748785211009055338111268128703827899029200774863601269098254536433395333256046481 : Int) * 1099511627776 < ((3448511298384 : Int)+1) * 3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) / ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2))))) + ((q11EdgeS005G007082F03LogK : Rat) * L2.lo))) = N3.frac (3448511298384) 1099511627776 := root129_rdn_cert (3448511298384 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3448511298650 : Int)-1) * 3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000 < (11476521657307032730190204030122064264141020596132395175803787940842455636458395429852449274693864214255849763749791432706349323223489448415566869844426871727986799 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (11476521657307032730190204030122064264141020596132395175803787940842455636458395429852449274693864214255849763749791432706349323223489448415566869844426871727986799 : Int) * 1099511627776 ≤ (3448511298650 : Int) * 3659135179164248851886740066811034867306473161746156104590210055186864314419801476318478819446797351734504578921483920280011519890939042044313600000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) / ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2))))) + ((q11EdgeS005G007082F03LogUp - q11EdgeS005G007082F03LogDown) / q11EdgeS005G007082F03LogDown)) + ((q11EdgeS005G007082F03LogK : Rat) * L2.hi))) = N3.frac (3448511298650) 1099511627776 := root129_rup_cert (3448511298650 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G007082F03LogPositive.lo = N3.frac (215531956149) (68719476736) := by simp only [q11EdgeS005G007082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G007082F03LogPositive.hi = N3.frac (1724255649325) (549755813888) := by simp only [q11EdgeS005G007082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3448511298384 : Int) * 68719476736 = (215531956149 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) / ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2))))) + ((q11EdgeS005G007082F03LogK : Rat) * L2.lo))) = q11EdgeS005G007082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3448511298650 : Int) * 549755813888 = (1724255649325 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G007082F03LogY * q11EdgeS005G007082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082F03LogY) * q11EdgeS005G007082F03LogP6) / ((1 : Rat) - (q11EdgeS005G007082F03LogY ^ 2))))) + ((q11EdgeS005G007082F03LogUp - q11EdgeS005G007082F03LogDown) / q11EdgeS005G007082F03LogDown)) + ((q11EdgeS005G007082F03LogK : Rat) * L2.hi))) = q11EdgeS005G007082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G007082F03LogValue : QI := ⟨((215531956149 : Rat) / 68719476736), ((1724255649325 : Rat) / 549755813888)⟩
theorem q11EdgeS005G007082F03LogValue_exact : logI q11EdgeS005G007082F03LogArgument = q11EdgeS005G007082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082F03LogArgument q11EdgeS005G007082F03LogK q11EdgeS005G007082F03LogPositive q11EdgeS005G007082F03LogValue q11EdgeS005G007082F03LogK_exact q11EdgeS005G007082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F03LogArgument = N3.frac (350900117147387830078036871592220959481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (350900117147387830078036871592220959481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082F03LogPositive.lo = N3.frac (215531956149) (68719476736) := by simp only [q11EdgeS005G007082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082F03LogPositive.hi = N3.frac (1724255649325) (549755813888) := by simp only [q11EdgeS005G007082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082F03LogValue.lo = N3.frac (215531956149) (68719476736) := by simp only [q11EdgeS005G007082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082F03LogValue.hi = N3.frac (1724255649325) (549755813888) := by simp only [q11EdgeS005G007082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (215531956149 : Int) * 68719476736 = (215531956149 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082F03LogPositive.lo = q11EdgeS005G007082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1724255649325 : Int) * 549755813888 = (1724255649325 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082F03LogPositive.hi = q11EdgeS005G007082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082F03AtanMagnitude : Rat := ((18191443830385957941 : Rat) / 4468947137000000000)
def q11EdgeS005G007082F03AtanReduced : Rat := ((4468947137000000000 : Rat) / 18191443830385957941)
def q11EdgeS005G007082F03AtanRatio : Rat := ((-315655282385957941 : Rat) / 77234722458543831764)
def q11EdgeS005G007082F03AtanDown : Rat := ((-280853807 : Rat) / 68719476736)
def q11EdgeS005G007082F03AtanUp : Rat := ((-4493660911 : Rat) / 1099511627776)
def q11EdgeS005G007082F03AtanIndex : Nat := 1
theorem q11EdgeS005G007082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082F03AtanArgument = q11EdgeS005G007082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082F03AtanArgument = N3.frac (18191443830385957941) (4468947137000000000) := by simp only [q11EdgeS005G007082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4468947137000000000 ≤ (18191443830385957941 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082F03AtanMagnitude = N3.frac (18191443830385957941) (4468947137000000000) := by simp only [q11EdgeS005G007082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18191443830385957941 : Int) * 4468947137000000000 = (18191443830385957941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082F03AtanArgument = q11EdgeS005G007082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082F03AtanMagnitude = q11EdgeS005G007082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G007082F03AtanMagnitude = N3.frac (18191443830385957941) (4468947137000000000) := by simp only [q11EdgeS005G007082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4468947137000000000 < (18191443830385957941 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (18191443830385957941 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18191443830385957941 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4468947137000000000 * (18191443830385957941 : Int) = (4468947137000000000 : Int) * 1 * (18191443830385957941 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G007082F03AtanMagnitude) = N3.frac (4468947137000000000) (18191443830385957941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G007082F03AtanReduced = N3.frac (4468947137000000000) (18191443830385957941) := by simp only [q11EdgeS005G007082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (18191443830385957941 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (18191443830385957941 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4468947137000000000 : Int) * 18191443830385957941 = (4468947137000000000 : Int) * 18191443830385957941 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G007082F03AtanMagnitude) = q11EdgeS005G007082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G007082F03AtanIndex_exact : atIdx q11EdgeS005G007082F03AtanReduced = q11EdgeS005G007082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G007082F03AtanReduced = N3.frac (4468947137000000000) (18191443830385957941) := by simp only [q11EdgeS005G007082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (18191443830385957941 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 18191443830385957941 ≤ (4468947137000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (18191443830385957941 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (4468947137000000000 : Int) * 8 < (3 : Int) * 18191443830385957941 := by decide +kernel
  have hBridge25 : q11EdgeS005G007082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G007082F03AtanIndex]
theorem q11EdgeS005G007082F03AtanRatio_exact : (q11EdgeS005G007082F03AtanReduced - (q11EdgeS005G007082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082F03AtanReduced * ((q11EdgeS005G007082F03AtanIndex : Rat) / 4)) = q11EdgeS005G007082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G007082F03AtanReduced = N3.frac (4468947137000000000) (18191443830385957941) := by simp only [q11EdgeS005G007082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G007082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G007082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (18191443830385957941 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (72765775321543831764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4468947137000000000 : Int) * 4 - (1 : Int) * 18191443830385957941) * (72765775321543831764 : Int) = (-315655282385957941 : Int) * 18191443830385957941 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082F03AtanReduced - ((q11EdgeS005G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-315655282385957941) (72765775321543831764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (18191443830385957941 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18191443830385957941 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4468947137000000000 : Int) * (1 : Int) * (18191443830385957941 : Int) = (1117236784250000000 : Int) * 18191443830385957941 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F03AtanReduced * ((q11EdgeS005G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1117236784250000000) (18191443830385957941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18191443830385957941 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18191443830385957941 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 18191443830385957941 + (1117236784250000000 : Int) * 1) * (18191443830385957941 : Int) = (19308680614635957941 : Int) * 1 * 18191443830385957941 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082F03AtanReduced * ((q11EdgeS005G007082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19308680614635957941) (18191443830385957941) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (72765775321543831764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (18191443830385957941 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (77234722458543831764 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19308680614635957941 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-315655282385957941 : Int) * 18191443830385957941 * (77234722458543831764 : Int) = (-315655282385957941 : Int) * 72765775321543831764 * (19308680614635957941 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082F03AtanReduced - ((q11EdgeS005G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082F03AtanReduced * ((q11EdgeS005G007082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-315655282385957941) (77234722458543831764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082F03AtanRatio = N3.frac (-315655282385957941) (77234722458543831764) := by simp only [q11EdgeS005G007082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (77234722458543831764 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (77234722458543831764 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-315655282385957941 : Int) * 77234722458543831764 = (-315655282385957941 : Int) * 77234722458543831764 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082F03AtanReduced - ((q11EdgeS005G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082F03AtanReduced * ((q11EdgeS005G007082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082F03AtanDown_exact : rdn q11EdgeS005G007082F03AtanRatio = q11EdgeS005G007082F03AtanDown := by
  have hBridge1 : q11EdgeS005G007082F03AtanRatio = N3.frac (-315655282385957941) (77234722458543831764) := by simp only [q11EdgeS005G007082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (77234722458543831764 : Nat) := by decide +kernel
  have hInt3 : (-4493660912 : Int) * 77234722458543831764 ≤ (-315655282385957941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-315655282385957941 : Int) * 1099511627776 < ((-4493660912 : Int)+1) * 77234722458543831764 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082F03AtanRatio) = N3.frac (-4493660912) 1099511627776 := root129_rdn_cert (-4493660912 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-4493660912 : Int) * 68719476736 = (-280853807 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082F03AtanRatio) = q11EdgeS005G007082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082F03AtanUp_exact : rup q11EdgeS005G007082F03AtanRatio = q11EdgeS005G007082F03AtanUp := by
  have hBridge1 : q11EdgeS005G007082F03AtanRatio = N3.frac (-315655282385957941) (77234722458543831764) := by simp only [q11EdgeS005G007082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (77234722458543831764 : Nat) := by decide +kernel
  have hInt3 : ((-4493660911 : Int)-1) * 77234722458543831764 < (-315655282385957941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-315655282385957941 : Int) * 1099511627776 ≤ (-4493660911 : Int) * 77234722458543831764 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082F03AtanRatio) = N3.frac (-4493660911) 1099511627776 := root129_rup_cert (-4493660911 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082F03AtanUp = N3.frac (-4493660911) (1099511627776) := by simp only [q11EdgeS005G007082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-4493660911 : Int) * 1099511627776 = (-4493660911 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082F03AtanRatio) = q11EdgeS005G007082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082F03AtanH0 : Rat := ((8137654741090007176924786121514607541764254342079320835478816468433207168525439126461307709094612225452241677413 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS005G007082F03AtanH1 : Rat := ((574402581430856001811457722794434930929537417797398590221681626205726822863792187505755323 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS005G007082F03AtanH2 : Rat := ((72980547404219616425296723379127482278201739866603360889389869497893 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS005G007082F03AtanH3 : Rat := ((2207745092940060547784446796802074404868099839 : Rat) / (693 * 2 ^ 144))
def q11EdgeS005G007082F03AtanH4 : Rat := ((51945321401817939811415 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G007082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082F03AtanP1 : Rat := ((78878860906393249 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G007082F03AtanP2 : Rat := ((6221874697890133207181001832776001 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G007082F03AtanP3 : Rat := ((490774388871883334922112520926859976523654235617249 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G007082F03AtanP4 : Rat := ((38711724756245436367230205131445588114289714628998685429869841552001 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G007082F03AtanP5 : Rat := ((3053536752494463877056694048651120902512161077287577018067691153511156930293388841249 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G007082F03AtanP6 : Rat := ((240859500772570564967778149964938430468183944232625908201405921765151342502177265131933331180026328001 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G007082F03AtanH6_exact : hsum (-q11EdgeS005G007082F03AtanDown ^ 2) 6 0 = q11EdgeS005G007082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge8 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (-78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082F03AtanH5_exact : hsum (-q11EdgeS005G007082F03AtanDown ^ 2) 5 1 = q11EdgeS005G007082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge8 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (-78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-78878860906393249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH6)) = q11EdgeS005G007082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F03AtanDown ^ 2) 5 0 q11EdgeS005G007082F03AtanH6 q11EdgeS005G007082F03AtanH5 q11EdgeS005G007082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5c0efd5161bfde08 : q11EdgeS005G007082F03AtanH4 = N3.frac (51945321401817939811415) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanH4_exact : hsum (-q11EdgeS005G007082F03AtanDown ^ 2) 4 2 = q11EdgeS005G007082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge8 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (-78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F03AtanH4 = N3.frac (51945321401817939811415) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_5c0efd5161bfde08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-78878860906393249 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-78878860906393249 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH5) = N3.frac (-78878860906393249) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-78878860906393249 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51945321401817939811415 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH5)) = N3.frac (51945321401817939811415) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51945321401817939811415 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51945321401817939811415 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH5)) = q11EdgeS005G007082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F03AtanDown ^ 2) 4 1 q11EdgeS005G007082F03AtanH5 q11EdgeS005G007082F03AtanH4 q11EdgeS005G007082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87efe052dc161e51 : q11EdgeS005G007082F03AtanH3 = N3.frac (2207745092940060547784446796802074404868099839) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanH3_exact : hsum (-q11EdgeS005G007082F03AtanDown ^ 2) 3 3 = q11EdgeS005G007082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge8 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (-78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F03AtanH3 = N3.frac (2207745092940060547784446796802074404868099839) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_87efe052dc161e51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F03AtanH4 = N3.frac (51945321401817939811415) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_5c0efd5161bfde08
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-78878860906393249 : Int) * (51945321401817939811415 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-4097387781591889655616027159054889137335 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH4) = N3.frac (-4097387781591889655616027159054889137335) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-4097387781591889655616027159054889137335 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2207745092940060547784446796802074404868099839 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH4)) = N3.frac (2207745092940060547784446796802074404868099839) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2207745092940060547784446796802074404868099839 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2207745092940060547784446796802074404868099839 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH4)) = q11EdgeS005G007082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F03AtanDown ^ 2) 3 2 q11EdgeS005G007082F03AtanH4 q11EdgeS005G007082F03AtanH3 q11EdgeS005G007082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c0a32e317c6cf4bf : q11EdgeS005G007082F03AtanH2 = N3.frac (72980547404219616425296723379127482278201739866603360889389869497893) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanH2_exact : hsum (-q11EdgeS005G007082F03AtanDown ^ 2) 2 4 = q11EdgeS005G007082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge8 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (-78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F03AtanH2 = N3.frac (72980547404219616425296723379127482278201739866603360889389869497893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c0a32e317c6cf4bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F03AtanH3 = N3.frac (2207745092940060547784446796802074404868099839) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_87efe052dc161e51
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-78878860906393249 : Int) * (2207745092940060547784446796802074404868099839 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-174144418102791272093961131225463758512249195434641969527586911 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH3) = N3.frac (-174144418102791272093961131225463758512249195434641969527586911) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-174144418102791272093961131225463758512249195434641969527586911 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72980547404219616425296723379127482278201739866603360889389869497893 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH3)) = N3.frac (72980547404219616425296723379127482278201739866603360889389869497893) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72980547404219616425296723379127482278201739866603360889389869497893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72980547404219616425296723379127482278201739866603360889389869497893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH3)) = q11EdgeS005G007082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F03AtanDown ^ 2) 2 3 q11EdgeS005G007082F03AtanH3 q11EdgeS005G007082F03AtanH2 q11EdgeS005G007082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5568b7cf0a19766b : q11EdgeS005G007082F03AtanH1 = N3.frac (574402581430856001811457722794434930929537417797398590221681626205726822863792187505755323) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanH1_exact : hsum (-q11EdgeS005G007082F03AtanDown ^ 2) 1 5 = q11EdgeS005G007082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge8 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (-78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F03AtanH1 = N3.frac (574402581430856001811457722794434930929537417797398590221681626205726822863792187505755323) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_5568b7cf0a19766b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F03AtanH2 = N3.frac (72980547404219616425296723379127482278201739866603360889389869497893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c0a32e317c6cf4bf
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-78878860906393249 : Int) * (72980547404219616425296723379127482278201739866603360889389869497893 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-5756622447569878008773815143139386489436373538023422054267105872396185683861234924357 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH2) = N3.frac (-5756622447569878008773815143139386489436373538023422054267105872396185683861234924357) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-5756622447569878008773815143139386489436373538023422054267105872396185683861234924357 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (574402581430856001811457722794434930929537417797398590221681626205726822863792187505755323 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH2)) = N3.frac (574402581430856001811457722794434930929537417797398590221681626205726822863792187505755323) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (574402581430856001811457722794434930929537417797398590221681626205726822863792187505755323 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (574402581430856001811457722794434930929537417797398590221681626205726822863792187505755323 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH2)) = q11EdgeS005G007082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F03AtanDown ^ 2) 1 4 q11EdgeS005G007082F03AtanH2 q11EdgeS005G007082F03AtanH1 q11EdgeS005G007082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_59ca1986d02b87a6 : q11EdgeS005G007082F03AtanH0 = N3.frac (8137654741090007176924786121514607541764254342079320835478816468433207168525439126461307709094612225452241677413) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanH0_exact : hsum (-q11EdgeS005G007082F03AtanDown ^ 2) 0 6 = q11EdgeS005G007082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge8 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (-78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F03AtanH0 = N3.frac (8137654741090007176924786121514607541764254342079320835478816468433207168525439126461307709094612225452241677413) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_59ca1986d02b87a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F03AtanH1 = N3.frac (574402581430856001811457722794434930929537417797398590221681626205726822863792187505755323) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_5568b7cf0a19766b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-78878860906393249 : Int) * (574402581430856001811457722794434930929537417797398590221681626205726822863792187505755323 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-45308221324957712264146360445258092485689888007516521946747925897103496679130140409320308611330553413014427 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH1) = N3.frac (-45308221324957712264146360445258092485689888007516521946747925897103496679130140409320308611330553413014427) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-45308221324957712264146360445258092485689888007516521946747925897103496679130140409320308611330553413014427 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8137654741090007176924786121514607541764254342079320835478816468433207168525439126461307709094612225452241677413 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH1)) = N3.frac (8137654741090007176924786121514607541764254342079320835478816468433207168525439126461307709094612225452241677413) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8137654741090007176924786121514607541764254342079320835478816468433207168525439126461307709094612225452241677413 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8137654741090007176924786121514607541764254342079320835478816468433207168525439126461307709094612225452241677413 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082F03AtanDown ^ 2)) * q11EdgeS005G007082F03AtanH1)) = q11EdgeS005G007082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F03AtanDown ^ 2) 0 5 q11EdgeS005G007082F03AtanH1 q11EdgeS005G007082F03AtanH0 q11EdgeS005G007082F03AtanH1_exact hBridge33
theorem q11EdgeS005G007082F03AtanP0_exact : (q11EdgeS005G007082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G007082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5a51a496322c750d : q11EdgeS005G007082F03AtanP1 = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanP1_exact : (q11EdgeS005G007082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G007082F03AtanP1 = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_5a51a496322c750d
  have hBridge2 : q11EdgeS005G007082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge10 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (78878860906393249 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F03AtanP0 * (q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78878860906393249 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (78878860906393249 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F03AtanP0 * (q11EdgeS005G007082F03AtanDown ^ 2)) = q11EdgeS005G007082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03AtanDown ^ 2) 0 q11EdgeS005G007082F03AtanP0 q11EdgeS005G007082F03AtanP1 q11EdgeS005G007082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7fdddefc940fc3fc : q11EdgeS005G007082F03AtanP2 = N3.frac (6221874697890133207181001832776001) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanP2_exact : (q11EdgeS005G007082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G007082F03AtanP2 = N3.frac (6221874697890133207181001832776001) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7fdddefc940fc3fc
  have hBridge2 : q11EdgeS005G007082F03AtanP1 = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_5a51a496322c750d
  have hBridge3 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge10 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78878860906393249 : Int) * (78878860906393249 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (6221874697890133207181001832776001 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F03AtanP1 * (q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (6221874697890133207181001832776001) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6221874697890133207181001832776001 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (6221874697890133207181001832776001 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F03AtanP1 * (q11EdgeS005G007082F03AtanDown ^ 2)) = q11EdgeS005G007082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03AtanDown ^ 2) 1 q11EdgeS005G007082F03AtanP1 q11EdgeS005G007082F03AtanP2 q11EdgeS005G007082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e0fb8cf3a9387f36 : q11EdgeS005G007082F03AtanP3 = N3.frac (490774388871883334922112520926859976523654235617249) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanP3_exact : (q11EdgeS005G007082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G007082F03AtanP3 = N3.frac (490774388871883334922112520926859976523654235617249) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e0fb8cf3a9387f36
  have hBridge2 : q11EdgeS005G007082F03AtanP2 = N3.frac (6221874697890133207181001832776001) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7fdddefc940fc3fc
  have hBridge3 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge10 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6221874697890133207181001832776001 : Int) * (78878860906393249 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (490774388871883334922112520926859976523654235617249 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F03AtanP2 * (q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (490774388871883334922112520926859976523654235617249) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (490774388871883334922112520926859976523654235617249 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (490774388871883334922112520926859976523654235617249 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F03AtanP2 * (q11EdgeS005G007082F03AtanDown ^ 2)) = q11EdgeS005G007082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03AtanDown ^ 2) 2 q11EdgeS005G007082F03AtanP2 q11EdgeS005G007082F03AtanP3 q11EdgeS005G007082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2c1ed6818cea3bd1 : q11EdgeS005G007082F03AtanP4 = N3.frac (38711724756245436367230205131445588114289714628998685429869841552001) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanP4_exact : (q11EdgeS005G007082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G007082F03AtanP4 = N3.frac (38711724756245436367230205131445588114289714628998685429869841552001) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_2c1ed6818cea3bd1
  have hBridge2 : q11EdgeS005G007082F03AtanP3 = N3.frac (490774388871883334922112520926859976523654235617249) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e0fb8cf3a9387f36
  have hBridge3 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge10 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (490774388871883334922112520926859976523654235617249 : Int) * (78878860906393249 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (38711724756245436367230205131445588114289714628998685429869841552001 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F03AtanP3 * (q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (38711724756245436367230205131445588114289714628998685429869841552001) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38711724756245436367230205131445588114289714628998685429869841552001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (38711724756245436367230205131445588114289714628998685429869841552001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F03AtanP3 * (q11EdgeS005G007082F03AtanDown ^ 2)) = q11EdgeS005G007082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03AtanDown ^ 2) 3 q11EdgeS005G007082F03AtanP3 q11EdgeS005G007082F03AtanP4 q11EdgeS005G007082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1924995b0f3cb9f3 : q11EdgeS005G007082F03AtanP5 = N3.frac (3053536752494463877056694048651120902512161077287577018067691153511156930293388841249) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanP5_exact : (q11EdgeS005G007082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G007082F03AtanP5 = N3.frac (3053536752494463877056694048651120902512161077287577018067691153511156930293388841249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1924995b0f3cb9f3
  have hBridge2 : q11EdgeS005G007082F03AtanP4 = N3.frac (38711724756245436367230205131445588114289714628998685429869841552001) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_2c1ed6818cea3bd1
  have hBridge3 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge10 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38711724756245436367230205131445588114289714628998685429869841552001 : Int) * (78878860906393249 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (3053536752494463877056694048651120902512161077287577018067691153511156930293388841249 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F03AtanP4 * (q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (3053536752494463877056694048651120902512161077287577018067691153511156930293388841249) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3053536752494463877056694048651120902512161077287577018067691153511156930293388841249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (3053536752494463877056694048651120902512161077287577018067691153511156930293388841249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F03AtanP4 * (q11EdgeS005G007082F03AtanDown ^ 2)) = q11EdgeS005G007082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03AtanDown ^ 2) 4 q11EdgeS005G007082F03AtanP4 q11EdgeS005G007082F03AtanP5 q11EdgeS005G007082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_45282126463dc2a0 : q11EdgeS005G007082F03AtanP6 = N3.frac (240859500772570564967778149964938430468183944232625908201405921765151342502177265131933331180026328001) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanP6_exact : (q11EdgeS005G007082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G007082F03AtanP6 = N3.frac (240859500772570564967778149964938430468183944232625908201405921765151342502177265131933331180026328001) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_45282126463dc2a0
  have hBridge2 : q11EdgeS005G007082F03AtanP5 = N3.frac (3053536752494463877056694048651120902512161077287577018067691153511156930293388841249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1924995b0f3cb9f3
  have hBridge3 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-280853807 : Int) * (-280853807 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (78878860906393249 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F03AtanDown ^ 2) = (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanDown) := pow_two q11EdgeS005G007082F03AtanDown
  have hBridge10 : (q11EdgeS005G007082F03AtanDown ^ 2) = N3.frac (78878860906393249) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3053536752494463877056694048651120902512161077287577018067691153511156930293388841249 : Int) * (78878860906393249 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (240859500772570564967778149964938430468183944232625908201405921765151342502177265131933331180026328001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F03AtanP5 * (q11EdgeS005G007082F03AtanDown ^ 2)) = N3.frac (240859500772570564967778149964938430468183944232625908201405921765151342502177265131933331180026328001) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240859500772570564967778149964938430468183944232625908201405921765151342502177265131933331180026328001 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (240859500772570564967778149964938430468183944232625908201405921765151342502177265131933331180026328001 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F03AtanP5 * (q11EdgeS005G007082F03AtanDown ^ 2)) = q11EdgeS005G007082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F03AtanDown ^ 2) 5 q11EdgeS005G007082F03AtanP5 q11EdgeS005G007082F03AtanP6 q11EdgeS005G007082F03AtanP5_exact hBridge19
def q11EdgeS005G007082F03AtanSeries : QI := ⟨((-10792927578532864599924279624681894494230076374958101534322266485381561317785440597658932245712063780310082699825800306753221291239400719663171 : Rat) / (3465 * 2 ^ 468)), ((-10792927576131039477392123752536032521626392849277282118744038128540677367687249493473723063996070388153358027409782692950869430042965006204861 : Rat) / (3465 * 2 ^ 468))⟩
def q11EdgeS005G007082F03AtanShifted : QI := ⟨((60668488935868955098397662861377459335018173056870445255743914870189547349855153738361119980394446557293863901807529477139765229737422164697386762309571162413 : Rat) / (330448150634765625 * 2 ^ 468)), ((60668488936098010992087183236854592579370102960917269430328880289173927684821414410278153431033547411618684948185201534418965379813068947433464020474040962771 : Rat) / (330448150634765625 * 2 ^ 468))⟩
def q11EdgeS005G007082F03AtanPositive : QI := ⟨((334935965873406351605036744853103072330294123703135064884952738586068059196864254570265508346657150505723274314941523005654075744831194958167334565226358223149 : Rat) / (330448150634765625 * 2 ^ 468)), ((334935965873635407499985513318422344512522757104347856915305387662443218071268197012262999363952713262210721356680790440267296963589697894173260520712402915027 : Rat) / (330448150634765625 * 2 ^ 468))⟩
def q11EdgeS005G007082F03AtanValue : QI := ⟨((1462245573405 : Rat) / 1099511627776), ((1462245573407 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_33517b0965e2e8d9 : q11EdgeS005G007082F03AtanSeries.lo = N3.frac (-10792927578532864599924279624681894494230076374958101534322266485381561317785440597658932245712063780310082699825800306753221291239400719663171) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9de56bed1ff788d1 : q11EdgeS005G007082F03AtanSeries.hi = N3.frac (-10792927576131039477392123752536032521626392849277282118744038128540677367687249493473723063996070388153358027409782692950869430042965006204861) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanSeries_exact : atser q11EdgeS005G007082F03AtanRatio = q11EdgeS005G007082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082F03AtanRatio q11EdgeS005G007082F03AtanDown q11EdgeS005G007082F03AtanUp q11EdgeS005G007082F03AtanH0 q11EdgeS005G007082F03AtanP6 q11EdgeS005G007082F03AtanSeries
    q11EdgeS005G007082F03AtanDown_exact q11EdgeS005G007082F03AtanUp_exact q11EdgeS005G007082F03AtanH0_exact q11EdgeS005G007082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F03AtanDown = N3.frac (-280853807) (68719476736) := by simp only [q11EdgeS005G007082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082F03AtanUp = N3.frac (-4493660911) (1099511627776) := by simp only [q11EdgeS005G007082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082F03AtanH0 = N3.frac (8137654741090007176924786121514607541764254342079320835478816468433207168525439126461307709094612225452241677413) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_59ca1986d02b87a6
  have hBridge7 : q11EdgeS005G007082F03AtanP6 = N3.frac (240859500772570564967778149964938430468183944232625908201405921765151342502177265131933331180026328001) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_45282126463dc2a0
  have hInt8 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-280853807 : Int) * 1 < (0 : Int) * 68719476736 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-280853807 : Int) * (8137654741090007176924786121514607541764254342079320835478816468433207168525439126461307709094612225452241677413 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-2285491314086727845296648734888142134215402328489257552618646273013761558500060155013412708297670366707004371785506961291 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanH0) = N3.frac (-2285491314086727845296648734888142134215402328489257552618646273013761558500060155013412708297670366707004371785506961291) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G007082F03AtanDown) = N3.frac (280853807) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-280853807) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (280853807 : Int) * (240859500772570564967778149964938430468183944232625908201405921765151342502177265131933331180026328001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (67646307744095884347341325749069874717594253114008679925197375880086914472897390701151833332102196579311549807 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G007082F03AtanDown) * q11EdgeS005G007082F03AtanP6) = N3.frac (67646307744095884347341325749069874717594253114008679925197375880086914472897390701151833332102196579311549807) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (67646307744095884347341325749069874717594253114008679925197375880086914472897390701151833332102196579311549807 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5203562134161221872872409673005374978276481008769898455784413529237454959453645438550141025546322813793196139 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G007082F03AtanDown) * q11EdgeS005G007082F03AtanP6) / (13 : Rat)) = N3.frac (5203562134161221872872409673005374978276481008769898455784413529237454959453645438550141025546322813793196139) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-2285491314086727845296648734888142134215402328489257552618646273013761558500060155013412708297670366707004371785506961291 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (5203562134161221872872409673005374978276481008769898455784413529237454959453645438550141025546322813793196139 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (-10792927578532864599924279624681894494230076374958101534322266485381561317785440597658932245712063780310082699825800306753221291239400719663171 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanH0) - (((-q11EdgeS005G007082F03AtanDown) * q11EdgeS005G007082F03AtanP6) / (13 : Rat))) = N3.frac (-10792927578532864599924279624681894494230076374958101534322266485381561317785440597658932245712063780310082699825800306753221291239400719663171) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-2285491314086727845296648734888142134215402328489257552618646273013761558500060155013412708297670366707004371785506961291 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (5203562134161221872872409673005374978276481008769898455784413529237454959453645438550141025546322813793196139 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (-10792927578532864599924279624645833808640339107379095735288339236782105304394665201360346259954448217441068936936647829446185274139813870419901 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanH0) + (((-q11EdgeS005G007082F03AtanDown) * q11EdgeS005G007082F03AtanP6) / (13 : Rat))) = N3.frac (-10792927578532864599924279624645833808640339107379095735288339236782105304394665201360346259954448217441068936936647829446185274139813870419901) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-4493660911 : Int) * 68719476736 - (-280853807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge44 : (q11EdgeS005G007082F03AtanUp - q11EdgeS005G007082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-10792927578532864599924279624645833808640339107379095735288339236782105304394665201360346259954448217441068936936647829446185274139813870419901 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 468 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (-10792927576131039477392123752536032521626392849277282118744038128540677367687249493473723063996070388153358027409782692950869430042965006204861 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanH0) + (((-q11EdgeS005G007082F03AtanDown) * q11EdgeS005G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G007082F03AtanUp - q11EdgeS005G007082F03AtanDown)) = N3.frac (-10792927576131039477392123752536032521626392849277282118744038128540677367687249493473723063996070388153358027409782692950869430042965006204861) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G007082F03AtanSeries.lo = N3.frac (-10792927578532864599924279624681894494230076374958101534322266485381561317785440597658932245712063780310082699825800306753221291239400719663171) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33517b0965e2e8d9
  have hBridge53 : q11EdgeS005G007082F03AtanSeries.hi = N3.frac (-10792927576131039477392123752536032521626392849277282118744038128540677367687249493473723063996070388153358027409782692950869430042965006204861) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9de56bed1ff788d1
  have hInt54 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-10792927578532864599924279624681894494230076374958101534322266485381561317785440597658932245712063780310082699825800306753221291239400719663171 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (-10792927578532864599924279624681894494230076374958101534322266485381561317785440597658932245712063780310082699825800306753221291239400719663171 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanH0) - (((-q11EdgeS005G007082F03AtanDown) * q11EdgeS005G007082F03AtanP6) / (13 : Rat))) = q11EdgeS005G007082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-10792927576131039477392123752536032521626392849277282118744038128540677367687249493473723063996070388153358027409782692950869430042965006204861 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (-10792927576131039477392123752536032521626392849277282118744038128540677367687249493473723063996070388153358027409782692950869430042965006204861 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G007082F03AtanDown * q11EdgeS005G007082F03AtanH0) + (((-q11EdgeS005G007082F03AtanDown) * q11EdgeS005G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G007082F03AtanUp - q11EdgeS005G007082F03AtanDown)) = q11EdgeS005G007082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_febe67728a52fcd2 : q11EdgeS005G007082F03AtanShifted.lo = N3.frac (60668488935868955098397662861377459335018173056870445255743914870189547349855153738361119980394446557293863901807529477139765229737422164697386762309571162413) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58ea0dc6c6f178b9 : q11EdgeS005G007082F03AtanShifted.hi = N3.frac (60668488936098010992087183236854592579370102960917269430328880289173927684821414410278153431033547411618684948185201534418965379813068947433464020474040962771) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanShifted_exact : atanS q11EdgeS005G007082F03AtanReduced = q11EdgeS005G007082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082F03AtanReduced q11EdgeS005G007082F03AtanRatio q11EdgeS005G007082F03AtanIndex q11EdgeS005G007082F03AtanSeries q11EdgeS005G007082F03AtanShifted
    q11EdgeS005G007082F03AtanIndex_exact q11EdgeS005G007082F03AtanRatio_exact q11EdgeS005G007082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082F03AtanSeries.lo = N3.frac (-10792927578532864599924279624681894494230076374958101534322266485381561317785440597658932245712063780310082699825800306753221291239400719663171) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33517b0965e2e8d9
  have hBridge9 : q11EdgeS005G007082F03AtanSeries.hi = N3.frac (-10792927576131039477392123752536032521626392849277282118744038128540677367687249493473723063996070388153358027409782692950869430042965006204861) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9de56bed1ff788d1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) + (-10792927578532864599924279624681894494230076374958101534322266485381561317785440597658932245712063780310082699825800306753221291239400719663171 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) = (60668488935868955098397662861377459335018173056870445255743914870189547349855153738361119980394446557293863901807529477139765229737422164697386762309571162413 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G007082F03AtanSeries.lo) = N3.frac (60668488935868955098397662861377459335018173056870445255743914870189547349855153738361119980394446557293863901807529477139765229737422164697386762309571162413) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) + (-10792927576131039477392123752536032521626392849277282118744038128540677367687249493473723063996070388153358027409782692950869430042965006204861 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) = (60668488936098010992087183236854592579370102960917269430328880289173927684821414410278153431033547411618684948185201534418965379813068947433464020474040962771 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G007082F03AtanSeries.hi) = N3.frac (60668488936098010992087183236854592579370102960917269430328880289173927684821414410278153431033547411618684948185201534418965379813068947433464020474040962771) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082F03AtanShifted.lo = N3.frac (60668488935868955098397662861377459335018173056870445255743914870189547349855153738361119980394446557293863901807529477139765229737422164697386762309571162413) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_febe67728a52fcd2
  have hBridge21 : q11EdgeS005G007082F03AtanShifted.hi = N3.frac (60668488936098010992087183236854592579370102960917269430328880289173927684821414410278153431033547411618684948185201534418965379813068947433464020474040962771) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_58ea0dc6c6f178b9
  have hInt22 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (60668488935868955098397662861377459335018173056870445255743914870189547349855153738361119980394446557293863901807529477139765229737422164697386762309571162413 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) = (60668488935868955098397662861377459335018173056870445255743914870189547349855153738361119980394446557293863901807529477139765229737422164697386762309571162413 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G007082F03AtanSeries.lo) = q11EdgeS005G007082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (60668488936098010992087183236854592579370102960917269430328880289173927684821414410278153431033547411618684948185201534418965379813068947433464020474040962771 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) = (60668488936098010992087183236854592579370102960917269430328880289173927684821414410278153431033547411618684948185201534418965379813068947433464020474040962771 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G007082F03AtanSeries.hi) = q11EdgeS005G007082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7d61274fa2df97f2 : q11EdgeS005G007082F03AtanPositive.lo = N3.frac (334935965873406351605036744853103072330294123703135064884952738586068059196864254570265508346657150505723274314941523005654075744831194958167334565226358223149) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e430953762b40ab4 : q11EdgeS005G007082F03AtanPositive.hi = N3.frac (334935965873635407499985513318422344512522757104347856915305387662443218071268197012262999363952713262210721356680790440267296963589697894173260520712402915027) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F03AtanPositive_exact : atanP q11EdgeS005G007082F03AtanMagnitude = q11EdgeS005G007082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082F03AtanMagnitude q11EdgeS005G007082F03AtanReduced q11EdgeS005G007082F03AtanShifted q11EdgeS005G007082F03AtanPositive
    q11EdgeS005G007082F03AtanReduced_exact q11EdgeS005G007082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F03AtanMagnitude = N3.frac (18191443830385957941) (4468947137000000000) := by simp only [q11EdgeS005G007082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4468947137000000000 < (18191443830385957941 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G007082F03AtanShifted.lo = N3.frac (60668488935868955098397662861377459335018173056870445255743914870189547349855153738361119980394446557293863901807529477139765229737422164697386762309571162413) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_febe67728a52fcd2
  have hBridge24 : q11EdgeS005G007082F03AtanShifted.hi = N3.frac (60668488936098010992087183236854592579370102960917269430328880289173927684821414410278153431033547411618684948185201534418965379813068947433464020474040962771) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_58ea0dc6c6f178b9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) - (60668488936098010992087183236854592579370102960917269430328880289173927684821414410278153431033547411618684948185201534418965379813068947433464020474040962771 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) = (334935965873406351605036744853103072330294123703135064884952738586068059196864254570265508346657150505723274314941523005654075744831194958167334565226358223149 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082F03AtanShifted.hi) = N3.frac (334935965873406351605036744853103072330294123703135064884952738586068059196864254570265508346657150505723274314941523005654075744831194958167334565226358223149) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) - (60668488935868955098397662861377459335018173056870445255743914870189547349855153738361119980394446557293863901807529477139765229737422164697386762309571162413 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) = (334935965873635407499985513318422344512522757104347856915305387662443218071268197012262999363952713262210721356680790440267296963589697894173260520712402915027 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082F03AtanShifted.lo) = N3.frac (334935965873635407499985513318422344512522757104347856915305387662443218071268197012262999363952713262210721356680790440267296963589697894173260520712402915027) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G007082F03AtanPositive.lo = N3.frac (334935965873406351605036744853103072330294123703135064884952738586068059196864254570265508346657150505723274314941523005654075744831194958167334565226358223149) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7d61274fa2df97f2
  have hBridge46 : q11EdgeS005G007082F03AtanPositive.hi = N3.frac (334935965873635407499985513318422344512522757104347856915305387662443218071268197012262999363952713262210721356680790440267296963589697894173260520712402915027) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e430953762b40ab4
  have hInt47 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (334935965873406351605036744853103072330294123703135064884952738586068059196864254570265508346657150505723274314941523005654075744831194958167334565226358223149 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) = (334935965873406351605036744853103072330294123703135064884952738586068059196864254570265508346657150505723274314941523005654075744831194958167334565226358223149 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082F03AtanShifted.hi) = q11EdgeS005G007082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (334935965873635407499985513318422344512522757104347856915305387662443218071268197012262999363952713262210721356680790440267296963589697894173260520712402915027 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) = (334935965873635407499985513318422344512522757104347856915305387662443218071268197012262999363952713262210721356680790440267296963589697894173260520712402915027 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082F03AtanShifted.lo) = q11EdgeS005G007082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G007082F03AtanValue_exact : atanI q11EdgeS005G007082F03AtanArgument = q11EdgeS005G007082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082F03AtanArgument q11EdgeS005G007082F03AtanMagnitude q11EdgeS005G007082F03AtanPositive q11EdgeS005G007082F03AtanValue
    q11EdgeS005G007082F03AtanMagnitude_exact q11EdgeS005G007082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F03AtanArgument = N3.frac (18191443830385957941) (4468947137000000000) := by simp only [q11EdgeS005G007082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4468947137000000000 ≤ (18191443830385957941 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082F03AtanPositive.lo = N3.frac (334935965873406351605036744853103072330294123703135064884952738586068059196864254570265508346657150505723274314941523005654075744831194958167334565226358223149) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7d61274fa2df97f2
  have hBridge10 : q11EdgeS005G007082F03AtanPositive.hi = N3.frac (334935965873635407499985513318422344512522757104347856915305387662443218071268197012262999363952713262210721356680790440267296963589697894173260520712402915027) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e430953762b40ab4
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1462245573405 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) ≤ (334935965873406351605036744853103072330294123703135064884952738586068059196864254570265508346657150505723274314941523005654075744831194958167334565226358223149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 121921773711745892803857120825372255676233874153486540553886934995515222196264821126137471661023388127148451958770051252433801135155848483222375835040034586624 rfl
  have hInt13 : (334935965873406351605036744853103072330294123703135064884952738586068059196864254570265508346657150505723274314941523005654075744831194958167334565226358223149 : Int) * 1099511627776 < ((1462245573405 : Int)+1) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 129927844256681894771483578607821315477302857324669167333649419020576291135027559306387727411295687339655761777801179401535938329159129820777624164959965413375 rfl
  have hBridge14 : (rdn q11EdgeS005G007082F03AtanPositive.lo) = N3.frac (1462245573405) 1099511627776 := root129_rdn_cert (1462245573405 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1462245573407 : Int)-1) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) < (334935965873635407499985513318422344512522757104347856915305387662443218071268197012262999363952713262210721356680790440267296963589697894173260520712402915027 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 121921775650126976658246782017979094886137400522132017945304460625914405017446254028194648276178713633681989431569327806408210679591677477811492253704180989951 rfl
  have hInt17 : (334935965873635407499985513318422344512522757104347856915305387662443218071268197012262999363952713262210721356680790440267296963589697894173260520712402915027 : Int) * 1099511627776 ≤ (1462245573407 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 129927842318300810917093917415214476267399330956023689942231893390177108313846126404330550796140361833122224305001902847561528784723300826188507746295819010048 rfl
  have hBridge18 : (rup q11EdgeS005G007082F03AtanPositive.hi) = N3.frac (1462245573407) 1099511627776 := root129_rup_cert (1462245573407 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082F03AtanValue.lo = N3.frac (1462245573405) (1099511627776) := by simp only [q11EdgeS005G007082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082F03AtanValue.hi = N3.frac (1462245573407) (1099511627776) := by simp only [q11EdgeS005G007082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1462245573405 : Int) * 1099511627776 = (1462245573405 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082F03AtanPositive.lo) = q11EdgeS005G007082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1462245573407 : Int) * 1099511627776 = (1462245573407 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082F03AtanPositive.hi) = q11EdgeS005G007082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082F03 : EV := ⟨⟨((4584743605279 : Rat) / 1099511627776), ((2292371802951 : Rat) / 549755813888)⟩, ⟨((215531956149 : Rat) / 137438953472), ((1724255649325 : Rat) / 1099511627776)⟩, ⟨((1462245573405 : Rat) / 1099511627776), ((1462245573407 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082F03AtU_exact : edge q11EdgeS005G007082F03U q11EdgeS005G007082Y = q11EdgeS005G007082F03 := by
  refine q11Edge082_exact q11EdgeS005G007082F03U q11EdgeS005G007082Y q11EdgeS005G007082F03LogArgument q11EdgeS005G007082F03AtanArgument q11EdgeS005G007082F03LogValue q11EdgeS005G007082F03AtanValue q11EdgeS005G007082F03
    q11EdgeS005G007082F03LogArgument_exact q11EdgeS005G007082F03AtanArgument_exact q11EdgeS005G007082F03LogValue_exact q11EdgeS005G007082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F03U = N3.frac (18191443830385957941) (3904186467964045000) := by simp only [q11EdgeS005G007082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 3904186467964045000 ≤ (18191443830385957941 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082F03LogValue.lo = N3.frac (215531956149) (68719476736) := by simp only [q11EdgeS005G007082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082F03LogValue.hi = N3.frac (1724255649325) (549755813888) := by simp only [q11EdgeS005G007082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (215531956149 : Int) * (137438953472 : Int) = (215531956149 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.lo) = N3.frac (215531956149) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1724255649325 : Int) * (1099511627776 : Int) = (1724255649325 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.hi) = N3.frac (1724255649325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082F03AtanValue.lo = N3.frac (1462245573405) (1099511627776) := by simp only [q11EdgeS005G007082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082F03AtanValue.hi = N3.frac (1462245573407) (1099511627776) := by simp only [q11EdgeS005G007082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((215531956149 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (78093002677 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.lo) - (1 : Rat)) = N3.frac (78093002677) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (536587302316522399323914240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (18191443830385957941 : Int) * (78093002677 : Int) * (536587302316522399323914240000 : Int) = (1420624471744825747429722408057 : Int) * 3904186467964045000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.lo) - (1 : Rat))) = N3.frac (1420624471744825747429722408057) (536587302316522399323914240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (1462245573405 : Int) * (13414682557913059983097856 : Int) = (20420931777684994035890625 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082F03AtanValue.lo) = N3.frac (20420931777684994035890625) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (536587302316522399323914240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (536587302316522399323914240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1420624471744825747429722408057 : Int) * 13414682557913059983097856 + (20420931777684994035890625 : Int) * 536587302316522399323914240000) * (536587302316522399323914240000 : Int) = (2237461742852225508865347408057 : Int) * 536587302316522399323914240000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F03AtanValue.lo)) = N3.frac (2237461742852225508865347408057) (536587302316522399323914240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1724255649325 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (624744021549 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.hi) - (1 : Rat)) = N3.frac (624744021549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (18191443830385957941 : Int) * (624744021549 : Int) * (4292698418532179194591313920000 : Int) = (11364995776378068008879111670609 : Int) * 3904186467964045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.hi) - (1 : Rat))) = N3.frac (11364995776378068008879111670609) (4292698418532179194591313920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (1462245573407 : Int) * (13414682557913059983097856 : Int) = (20420931777712924955496875 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082F03AtanValue.hi) = N3.frac (20420931777712924955496875) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((11364995776378068008879111670609 : Int) * 13414682557913059983097856 + (20420931777712924955496875 : Int) * 4292698418532179194591313920000) * (4292698418532179194591313920000 : Int) = (17899693945246203994638111670609 : Int) * 4292698418532179194591313920000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F03AtanValue.hi)) = N3.frac (17899693945246203994638111670609) (4292698418532179194591313920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (536587302316522399323914240000 : Nat) := by decide +kernel
  have hInt79 : (4584743605279 : Int) * 536587302316522399323914240000 ≤ (2237461742852225508865347408057 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2237461742852225508865347408057 : Int) * 1099511627776 < ((4584743605279 : Int)+1) * 536587302316522399323914240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F03AtanValue.lo))) = N3.frac (4584743605279) 1099511627776 := root129_rdn_cert (4584743605279 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4292698418532179194591313920000 : Nat) := by decide +kernel
  have hInt83 : ((4584743605902 : Int)-1) * 4292698418532179194591313920000 < (17899693945246203994638111670609 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (17899693945246203994638111670609 : Int) * 1099511627776 ≤ (4584743605902 : Int) * 4292698418532179194591313920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F03AtanValue.hi))) = N3.frac (4584743605902) 1099511627776 := root129_rup_cert (4584743605902 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082F03.g.lo = N3.frac (4584743605279) (1099511627776) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4584743605279 : Int) * 1099511627776 = (4584743605279 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F03AtanValue.lo))) = q11EdgeS005G007082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082F03.g.hi = N3.frac (2292371802951) (549755813888) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4584743605902 : Int) * 549755813888 = (2292371802951 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F03AtanValue.hi))) = q11EdgeS005G007082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082F03.l.lo = N3.frac (215531956149) (137438953472) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (215531956149 : Int) * 137438953472 = (215531956149 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.lo) = q11EdgeS005G007082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082F03.l.hi = N3.frac (1724255649325) (1099511627776) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1724255649325 : Int) * 1099511627776 = (1724255649325 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F03LogValue.hi) = q11EdgeS005G007082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082F03.a.lo = N3.frac (1462245573405) (1099511627776) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1462245573405 : Int) * 1099511627776 = (1462245573405 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082F03AtanValue.lo = q11EdgeS005G007082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082F03.a.hi = N3.frac (1462245573407) (1099511627776) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1462245573407 : Int) * 1099511627776 = (1462245573407 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082F03AtanValue.hi = q11EdgeS005G007082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082F03_exact : edge (q11EdgeS005G007082X + frequencyEdge 3) q11EdgeS005G007082Y = q11EdgeS005G007082F03 := by
  rw [q11EdgeS005G007082F03U_exact]
  exact q11EdgeS005G007082F03AtU_exact

end Li2Lean.P0.Q11Data
end
