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

def q11EdgeS005G007082P02U : Rat := ((2574697958529777941 : Rat) / 3904186467964045000)
def q11EdgeS005G007082P02LogArgument : Rat := ((26600558090957902899052953622770199481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082P02AtanArgument : Rat := ((2574697958529777941 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082P02U_exact : q11EdgeS005G007082X - pinnedEdge 2 = q11EdgeS005G007082P02U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 32 - (16 : Int) * 3904186467964045000) * (3904186467964045000 : Int) = (2574697958529777941 : Int) * 3904186467964045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X - pinnedEdge 2) = N3.frac (2574697958529777941) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082P02U = N3.frac (2574697958529777941) (3904186467964045000) := by simp only [q11EdgeS005G007082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2574697958529777941 : Int) * 3904186467964045000 = (2574697958529777941 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X - pinnedEdge 2) = q11EdgeS005G007082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082P02LogArgument_exact : q11EdgeS005G007082P02U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082P02LogArgument := by
  have hBridge1 : q11EdgeS005G007082P02U = N3.frac (2574697958529777941) (3904186467964045000) := by simp only [q11EdgeS005G007082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2574697958529777941 : Int) * (2574697958529777941 : Int) * (15242671976633564975087412762025000000 : Int) = (6629069577657406130052953622770199481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P02U * q11EdgeS005G007082P02U) = N3.frac (6629069577657406130052953622770199481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02U ^ 2) = (q11EdgeS005G007082P02U * q11EdgeS005G007082P02U) := pow_two q11EdgeS005G007082P02U
  have hBridge8 : (q11EdgeS005G007082P02U ^ 2) = N3.frac (6629069577657406130052953622770199481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6629069577657406130052953622770199481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (26600558090957902899052953622770199481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082P02U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (26600558090957902899052953622770199481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082P02LogArgument = N3.frac (26600558090957902899052953622770199481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26600558090957902899052953622770199481 : Int) * 15242671976633564975087412762025000000 = (26600558090957902899052953622770199481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082P02U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082P02AtanArgument_exact : q11EdgeS005G007082P02U / q11EdgeS005G007082Y = q11EdgeS005G007082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G007082P02U = N3.frac (2574697958529777941) (3904186467964045000) := by simp only [q11EdgeS005G007082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2574697958529777941 : Int) * 780837293592809 * (4468947137000000000 : Int) = (2574697958529777941 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P02U / q11EdgeS005G007082Y) = N3.frac (2574697958529777941) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082P02AtanArgument = N3.frac (2574697958529777941) (4468947137000000000) := by simp only [q11EdgeS005G007082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2574697958529777941 : Int) * 4468947137000000000 = (2574697958529777941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P02U / q11EdgeS005G007082Y) = q11EdgeS005G007082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082P02LogK : Int := 1
def q11EdgeS005G007082P02LogDown : Rat := ((959399473109 : Rat) / 1099511627776)
def q11EdgeS005G007082P02LogUp : Rat := ((479699736555 : Rat) / 549755813888)
def q11EdgeS005G007082P02LogY : Rat := ((-140112154667 : Rat) / 2058911100885)
theorem q11EdgeS005G007082P02LogK_exact : logRed q11EdgeS005G007082P02LogArgument = q11EdgeS005G007082P02LogK := by
  have hBridge1 : q11EdgeS005G007082P02LogArgument = N3.frac (26600558090957902899052953622770199481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4539186882374687332804295354188961079 : Int) * 26600558090957902899052953622770199481 + (7921505136069273345073074552418399159 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082P02LogArgument.num = (26600558090957902899052953622770199481 : Int) ∧ q11EdgeS005G007082P02LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (-4539186882374687332804295354188961079) (7921505136069273345073074552418399159) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 26600558090957902899052953622770199481 := by decide +kernel
  have hInt6 : (26600558090957902899052953622770199481 : Nat) < 2 ^ (124 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 26600558090957902899052953622770199481 = 124 := N3.log2 hInt5 hInt6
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
  have hInt21 : (26600558090957902899052953622770199481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (26600558090957902899052953622770199481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P02LogArgument / pow2z (1 : Int)) = N3.frac (26600558090957902899052953622770199481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (26600558090957902899052953622770199481 : Int) * 3 ≤ (4 : Int) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (30485343953267129950174825524050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 30485343953267129950174825524050000000 ≤ (26600558090957902899052953622770199481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 123 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26600558090957902899052953622770199481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G007082P02LogDown_exact : rdn (q11EdgeS005G007082P02LogArgument / pow2z q11EdgeS005G007082P02LogK) = q11EdgeS005G007082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P02LogArgument = N3.frac (26600558090957902899052953622770199481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26600558090957902899052953622770199481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (26600558090957902899052953622770199481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P02LogArgument / pow2z q11EdgeS005G007082P02LogK) = N3.frac (26600558090957902899052953622770199481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : (959399473109 : Int) * 30485343953267129950174825524050000000 ≤ (26600558090957902899052953622770199481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (26600558090957902899052953622770199481 : Int) * 1099511627776 < ((959399473109 : Int)+1) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082P02LogArgument / pow2z q11EdgeS005G007082P02LogK)) = N3.frac (959399473109) 1099511627776 := root129_rdn_cert (959399473109 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P02LogDown = N3.frac (959399473109) (1099511627776) := by simp only [q11EdgeS005G007082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (959399473109 : Int) * 1099511627776 = (959399473109 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082P02LogArgument / pow2z q11EdgeS005G007082P02LogK)) = q11EdgeS005G007082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P02LogUp_exact : rup (q11EdgeS005G007082P02LogArgument / pow2z q11EdgeS005G007082P02LogK) = q11EdgeS005G007082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P02LogArgument = N3.frac (26600558090957902899052953622770199481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26600558090957902899052953622770199481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (26600558090957902899052953622770199481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P02LogArgument / pow2z q11EdgeS005G007082P02LogK) = N3.frac (26600558090957902899052953622770199481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : ((959399473110 : Int)-1) * 30485343953267129950174825524050000000 < (26600558090957902899052953622770199481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (26600558090957902899052953622770199481 : Int) * 1099511627776 ≤ (959399473110 : Int) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082P02LogArgument / pow2z q11EdgeS005G007082P02LogK)) = N3.frac (959399473110) 1099511627776 := root129_rup_cert (959399473110 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P02LogUp = N3.frac (479699736555) (549755813888) := by simp only [q11EdgeS005G007082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (959399473110 : Int) * 549755813888 = (479699736555 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082P02LogArgument / pow2z q11EdgeS005G007082P02LogK)) = q11EdgeS005G007082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P02LogY_exact : logCoordinate q11EdgeS005G007082P02LogDown = q11EdgeS005G007082P02LogY := by
  have hBridge1 : q11EdgeS005G007082P02LogDown = N3.frac (959399473109) (1099511627776) := by simp only [q11EdgeS005G007082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((959399473109 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-140112154667 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082P02LogDown - (1 : Rat)) = N3.frac (-140112154667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((959399473109 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2058911100885 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P02LogDown + (1 : Rat)) = N3.frac (2058911100885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-140112154667 : Int) * 1099511627776 * (2058911100885 : Int) = (-140112154667 : Int) * 1099511627776 * (2058911100885 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082P02LogDown - (1 : Rat)) / (q11EdgeS005G007082P02LogDown + (1 : Rat))) = N3.frac (-140112154667) (2058911100885) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082P02LogDown = ((q11EdgeS005G007082P02LogDown - (1 : Rat)) / (q11EdgeS005G007082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082P02LogDown = N3.frac (-140112154667) (2058911100885) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-140112154667 : Int) * 2058911100885 = (-140112154667 : Int) * 2058911100885 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082P02LogDown = q11EdgeS005G007082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082P02LogH0 : Rat := ((11729943631336081771714917055749758941028941920769267030781304254473585852761576583706139091406618002925524470218653099407452 : Rat) / 11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125)
def q11EdgeS005G007082P02LogH1 : Rat := ((923499743675972114139926480454176085036844036632301143568924092636302869244165860643822918979109943 : Rat) / 2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125)
def q11EdgeS005G007082P02LogH2 : Rat := ((130780555612656638124029172607335864251233169105006994180193569908166694112 : Rat) / 651739115324297565714366313866202856643859358034270271259218702813108078125)
def q11EdgeS005G007082P02LogH3 : Rat := ((22042859787729535066532516942877203391892110282383 : Rat) / 153744148818010810847254625555926510194945281983125)
def q11EdgeS005G007082P02LogH4 : Rat := ((577863541701125593759796 : Rat) / 5181140459424701013957275)
def q11EdgeS005G007082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P02LogP1 : Rat := ((19631415885429329880889 : Rat) / 4239114921347482647783225)
def q11EdgeS005G007082P02LogP2 : Rat := ((385392489666687040112363269190154162927430321 : Rat) / 17970095316390873995133657532510890802006591400625)
def q11EdgeS005G007082P02LogP3 : Rat := ((7565800243767758826269594377912804407230141236171230244265777035369 : Rat) / 76177299193749066122458400322023710516814730159849771965363225004129515625)
def q11EdgeS005G007082P02LogP4 : Rat := ((148527371091487476990364649424524924983467451883149496784607646953190413866419004310163041 : Rat) / 322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625)
def q11EdgeS005G007082P02LogP5 : Rat := ((2915802592266484282606681191073183104036983825717897936418303896090050031761954113424224475104754561004700023449 : Rat) / 1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625)
def q11EdgeS005G007082P02LogP6 : Rat := ((57241333328596278878301237471163124036304298255824698638757295766417526890964126333871822530695571617757792421470298432601534676966161 : Rat) / 5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625)
theorem q11EdgeS005G007082P02LogH6_exact : hsum (q11EdgeS005G007082P02LogY ^ 2) 6 0 = q11EdgeS005G007082P02LogH6 := by
  have hBridge1 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge8 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082P02LogH5_exact : hsum (q11EdgeS005G007082P02LogY ^ 2) 5 1 = q11EdgeS005G007082P02LogH5 := by
  have hBridge1 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge8 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19631415885429329880889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4239114921347482647783225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH6)) = q11EdgeS005G007082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 5 0 q11EdgeS005G007082P02LogH6 q11EdgeS005G007082P02LogH5 q11EdgeS005G007082P02LogH6_exact hBridge32
theorem q11EdgeS005G007082P02LogH4_exact : hsum (q11EdgeS005G007082P02LogY ^ 2) 4 2 = q11EdgeS005G007082P02LogH4 := by
  have hBridge1 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge8 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P02LogH4 = N3.frac (577863541701125593759796) (5181140459424701013957275) := by simp only [q11EdgeS005G007082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46630264134822309125615475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19631415885429329880889 : Int) * (1 : Int) * (46630264134822309125615475 : Int) = (19631415885429329880889 : Int) * 4239114921347482647783225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH5) = N3.frac (19631415885429329880889) (46630264134822309125615475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46630264134822309125615475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5181140459424701013957275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46630264134822309125615475 + (19631415885429329880889 : Int) * 9) * (5181140459424701013957275 : Int) = (577863541701125593759796 : Int) * 9 * 46630264134822309125615475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH5)) = N3.frac (577863541701125593759796) (5181140459424701013957275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5181140459424701013957275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5181140459424701013957275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (577863541701125593759796 : Int) * 5181140459424701013957275 = (577863541701125593759796 : Int) * 5181140459424701013957275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH5)) = q11EdgeS005G007082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 4 1 q11EdgeS005G007082P02LogH5 q11EdgeS005G007082P02LogH4 q11EdgeS005G007082P02LogH5_exact hBridge32
theorem q11EdgeS005G007082P02LogH3_exact : hsum (q11EdgeS005G007082P02LogY ^ 2) 3 3 = q11EdgeS005G007082P02LogH3 := by
  have hBridge1 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge8 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P02LogH3 = N3.frac (22042859787729535066532516942877203391892110282383) (153744148818010810847254625555926510194945281983125) := by simp only [q11EdgeS005G007082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P02LogH4 = N3.frac (577863541701125593759796) (5181140459424701013957275) := by simp only [q11EdgeS005G007082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5181140459424701013957275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21963449831144401549607803650846644313563611711875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19631415885429329880889 : Int) * (577863541701125593759796 : Int) * (21963449831144401549607803650846644313563611711875 : Int) = (11344279512161930989244756004365582618356938644 : Int) * 4239114921347482647783225 * 5181140459424701013957275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH4) = N3.frac (11344279512161930989244756004365582618356938644) (21963449831144401549607803650846644313563611711875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21963449831144401549607803650846644313563611711875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (153744148818010810847254625555926510194945281983125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21963449831144401549607803650846644313563611711875 + (11344279512161930989244756004365582618356938644 : Int) * 7) * (153744148818010810847254625555926510194945281983125 : Int) = (22042859787729535066532516942877203391892110282383 : Int) * 7 * 21963449831144401549607803650846644313563611711875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH4)) = N3.frac (22042859787729535066532516942877203391892110282383) (153744148818010810847254625555926510194945281983125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153744148818010810847254625555926510194945281983125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (153744148818010810847254625555926510194945281983125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22042859787729535066532516942877203391892110282383 : Int) * 153744148818010810847254625555926510194945281983125 = (22042859787729535066532516942877203391892110282383 : Int) * 153744148818010810847254625555926510194945281983125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH4)) = q11EdgeS005G007082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 3 2 q11EdgeS005G007082P02LogH4 q11EdgeS005G007082P02LogH3 q11EdgeS005G007082P02LogH4_exact hBridge32
theorem q11EdgeS005G007082P02LogH2_exact : hsum (q11EdgeS005G007082P02LogY ^ 2) 2 4 = q11EdgeS005G007082P02LogH2 := by
  have hBridge1 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge8 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P02LogH2 = N3.frac (130780555612656638124029172607335864251233169105006994180193569908166694112) (651739115324297565714366313866202856643859358034270271259218702813108078125) := by simp only [q11EdgeS005G007082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P02LogH3 = N3.frac (22042859787729535066532516942877203391892110282383) (153744148818010810847254625555926510194945281983125) := by simp only [q11EdgeS005G007082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (153744148818010810847254625555926510194945281983125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (651739115324297565714366313866202856643859358034270271259218702813108078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19631415885429329880889 : Int) * (22042859787729535066532516942877203391892110282383 : Int) * (651739115324297565714366313866202856643859358034270271259218702813108078125 : Int) = (432732547797124981155909834095292922461297498152939928349829345545078487 : Int) * 4239114921347482647783225 * 153744148818010810847254625555926510194945281983125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH3) = N3.frac (432732547797124981155909834095292922461297498152939928349829345545078487) (651739115324297565714366313866202856643859358034270271259218702813108078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (651739115324297565714366313866202856643859358034270271259218702813108078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (651739115324297565714366313866202856643859358034270271259218702813108078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 651739115324297565714366313866202856643859358034270271259218702813108078125 + (432732547797124981155909834095292922461297498152939928349829345545078487 : Int) * 5) * (651739115324297565714366313866202856643859358034270271259218702813108078125 : Int) = (130780555612656638124029172607335864251233169105006994180193569908166694112 : Int) * 5 * 651739115324297565714366313866202856643859358034270271259218702813108078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH3)) = N3.frac (130780555612656638124029172607335864251233169105006994180193569908166694112) (651739115324297565714366313866202856643859358034270271259218702813108078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (651739115324297565714366313866202856643859358034270271259218702813108078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (651739115324297565714366313866202856643859358034270271259218702813108078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (130780555612656638124029172607335864251233169105006994180193569908166694112 : Int) * 651739115324297565714366313866202856643859358034270271259218702813108078125 = (130780555612656638124029172607335864251233169105006994180193569908166694112 : Int) * 651739115324297565714366313866202856643859358034270271259218702813108078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH3)) = q11EdgeS005G007082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 2 3 q11EdgeS005G007082P02LogH3 q11EdgeS005G007082P02LogH2 q11EdgeS005G007082P02LogH3_exact hBridge32
theorem q11EdgeS005G007082P02LogH1_exact : hsum (q11EdgeS005G007082P02LogY ^ 2) 1 5 = q11EdgeS005G007082P02LogH1 := by
  have hBridge1 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge8 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P02LogH1 = N3.frac (923499743675972114139926480454176085036844036632301143568924092636302869244165860643822918979109943) (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125) := by simp only [q11EdgeS005G007082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P02LogH2 = N3.frac (130780555612656638124029172607335864251233169105006994180193569908166694112) (651739115324297565714366313866202856643859358034270271259218702813108078125) := by simp only [q11EdgeS005G007082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (651739115324297565714366313866202856643859358034270271259218702813108078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19631415885429329880889 : Int) * (130780555612656638124029172607335864251233169105006994180193569908166694112 : Int) * (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 : Int) = (2567407476959581433082542014193704774076131194973525348248373248214936051589889670571461857625568 : Int) * 4239114921347482647783225 * 651739115324297565714366313866202856643859358034270271259218702813108078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH2) = N3.frac (2567407476959581433082542014193704774076131194973525348248373248214936051589889670571461857625568) (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 + (2567407476959581433082542014193704774076131194973525348248373248214936051589889670571461857625568 : Int) * 3) * (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 : Int) = (923499743675972114139926480454176085036844036632301143568924092636302869244165860643822918979109943 : Int) * 3 * 2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH2)) = N3.frac (923499743675972114139926480454176085036844036632301143568924092636302869244165860643822918979109943) (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (923499743675972114139926480454176085036844036632301143568924092636302869244165860643822918979109943 : Int) * 2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 = (923499743675972114139926480454176085036844036632301143568924092636302869244165860643822918979109943 : Int) * 2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH2)) = q11EdgeS005G007082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 1 4 q11EdgeS005G007082P02LogH2 q11EdgeS005G007082P02LogH1 q11EdgeS005G007082P02LogH2_exact hBridge32
theorem q11EdgeS005G007082P02LogH0_exact : hsum (q11EdgeS005G007082P02LogY ^ 2) 0 6 = q11EdgeS005G007082P02LogH0 := by
  have hBridge1 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge8 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P02LogH0 = N3.frac (11729943631336081771714917055749758941028941920769267030781304254473585852761576583706139091406618002925524470218653099407452) (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125) := by simp only [q11EdgeS005G007082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P02LogH1 = N3.frac (923499743675972114139926480454176085036844036632301143568924092636302869244165860643822918979109943) (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125) := by simp only [q11EdgeS005G007082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19631415885429329880889 : Int) * (923499743675972114139926480454176085036844036632301143568924092636302869244165860643822918979109943 : Int) * (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 : Int) = (18129607538190393289297012959895234558912019236222379159386457827197952344004421933067768249181939584830554124307425579327 : Int) * 4239114921347482647783225 * 2762797008597037598120531815319947140788303716311982854662027158164263799577727912919754371364453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH1) = N3.frac (18129607538190393289297012959895234558912019236222379159386457827197952344004421933067768249181939584830554124307425579327) (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 + (18129607538190393289297012959895234558912019236222379159386457827197952344004421933067768249181939584830554124307425579327 : Int) * 1) * (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 : Int) = (11729943631336081771714917055749758941028941920769267030781304254473585852761576583706139091406618002925524470218653099407452 : Int) * 1 * 11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH1)) = N3.frac (11729943631336081771714917055749758941028941920769267030781304254473585852761576583706139091406618002925524470218653099407452) (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11729943631336081771714917055749758941028941920769267030781304254473585852761576583706139091406618002925524470218653099407452 : Int) * 11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 = (11729943631336081771714917055749758941028941920769267030781304254473585852761576583706139091406618002925524470218653099407452 : Int) * 11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P02LogY ^ 2) * q11EdgeS005G007082P02LogH1)) = q11EdgeS005G007082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 0 5 q11EdgeS005G007082P02LogH1 q11EdgeS005G007082P02LogH0 q11EdgeS005G007082P02LogH1_exact hBridge32
theorem q11EdgeS005G007082P02LogP0_exact : (q11EdgeS005G007082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P02LogP0 := by
  have hBridge1 : q11EdgeS005G007082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082P02LogP1_exact : (q11EdgeS005G007082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P02LogP1 := by
  have hBridge1 : q11EdgeS005G007082P02LogP1 = N3.frac (19631415885429329880889) (4239114921347482647783225) := by simp only [q11EdgeS005G007082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge10 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (19631415885429329880889 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 1 * 4239114921347482647783225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P02LogP0 * (q11EdgeS005G007082P02LogY ^ 2)) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19631415885429329880889 : Int) * 4239114921347482647783225 = (19631415885429329880889 : Int) * 4239114921347482647783225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P02LogP0 * (q11EdgeS005G007082P02LogY ^ 2)) = q11EdgeS005G007082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 0 q11EdgeS005G007082P02LogP0 q11EdgeS005G007082P02LogP1 q11EdgeS005G007082P02LogP0_exact hBridge19
theorem q11EdgeS005G007082P02LogP2_exact : (q11EdgeS005G007082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P02LogP2 := by
  have hBridge1 : q11EdgeS005G007082P02LogP2 = N3.frac (385392489666687040112363269190154162927430321) (17970095316390873995133657532510890802006591400625) := by simp only [q11EdgeS005G007082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P02LogP1 = N3.frac (19631415885429329880889) (4239114921347482647783225) := by simp only [q11EdgeS005G007082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge10 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge9.trans hBridge8
  have hInt11 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17970095316390873995133657532510890802006591400625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19631415885429329880889 : Int) * (19631415885429329880889 : Int) * (17970095316390873995133657532510890802006591400625 : Int) = (385392489666687040112363269190154162927430321 : Int) * 4239114921347482647783225 * 4239114921347482647783225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P02LogP1 * (q11EdgeS005G007082P02LogY ^ 2)) = N3.frac (385392489666687040112363269190154162927430321) (17970095316390873995133657532510890802006591400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17970095316390873995133657532510890802006591400625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17970095316390873995133657532510890802006591400625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (385392489666687040112363269190154162927430321 : Int) * 17970095316390873995133657532510890802006591400625 = (385392489666687040112363269190154162927430321 : Int) * 17970095316390873995133657532510890802006591400625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P02LogP1 * (q11EdgeS005G007082P02LogY ^ 2)) = q11EdgeS005G007082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 1 q11EdgeS005G007082P02LogP1 q11EdgeS005G007082P02LogP2 q11EdgeS005G007082P02LogP1_exact hBridge19
theorem q11EdgeS005G007082P02LogP3_exact : (q11EdgeS005G007082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P02LogP3 := by
  have hBridge1 : q11EdgeS005G007082P02LogP3 = N3.frac (7565800243767758826269594377912804407230141236171230244265777035369) (76177299193749066122458400322023710516814730159849771965363225004129515625) := by simp only [q11EdgeS005G007082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P02LogP2 = N3.frac (385392489666687040112363269190154162927430321) (17970095316390873995133657532510890802006591400625) := by simp only [q11EdgeS005G007082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge10 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge9.trans hBridge8
  have hInt11 : (17970095316390873995133657532510890802006591400625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (76177299193749066122458400322023710516814730159849771965363225004129515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (385392489666687040112363269190154162927430321 : Int) * (19631415885429329880889 : Int) * (76177299193749066122458400322023710516814730159849771965363225004129515625 : Int) = (7565800243767758826269594377912804407230141236171230244265777035369 : Int) * 17970095316390873995133657532510890802006591400625 * 4239114921347482647783225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P02LogP2 * (q11EdgeS005G007082P02LogY ^ 2)) = N3.frac (7565800243767758826269594377912804407230141236171230244265777035369) (76177299193749066122458400322023710516814730159849771965363225004129515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76177299193749066122458400322023710516814730159849771965363225004129515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (76177299193749066122458400322023710516814730159849771965363225004129515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7565800243767758826269594377912804407230141236171230244265777035369 : Int) * 76177299193749066122458400322023710516814730159849771965363225004129515625 = (7565800243767758826269594377912804407230141236171230244265777035369 : Int) * 76177299193749066122458400322023710516814730159849771965363225004129515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P02LogP2 * (q11EdgeS005G007082P02LogY ^ 2)) = q11EdgeS005G007082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 2 q11EdgeS005G007082P02LogP2 q11EdgeS005G007082P02LogP3 q11EdgeS005G007082P02LogP2_exact hBridge19
theorem q11EdgeS005G007082P02LogP4_exact : (q11EdgeS005G007082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P02LogP4 := by
  have hBridge1 : q11EdgeS005G007082P02LogP4 = N3.frac (148527371091487476990364649424524924983467451883149496784607646953190413866419004310163041) (322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625) := by simp only [q11EdgeS005G007082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P02LogP3 = N3.frac (7565800243767758826269594377912804407230141236171230244265777035369) (76177299193749066122458400322023710516814730159849771965363225004129515625) := by simp only [q11EdgeS005G007082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge10 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge9.trans hBridge8
  have hInt11 : (76177299193749066122458400322023710516814730159849771965363225004129515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7565800243767758826269594377912804407230141236171230244265777035369 : Int) * (19631415885429329880889 : Int) * (322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625 : Int) = (148527371091487476990364649424524924983467451883149496784607646953190413866419004310163041 : Int) * 76177299193749066122458400322023710516814730159849771965363225004129515625 * 4239114921347482647783225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P02LogP3 * (q11EdgeS005G007082P02LogY ^ 2)) = N3.frac (148527371091487476990364649424524924983467451883149496784607646953190413866419004310163041) (322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148527371091487476990364649424524924983467451883149496784607646953190413866419004310163041 : Int) * 322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625 = (148527371091487476990364649424524924983467451883149496784607646953190413866419004310163041 : Int) * 322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P02LogP3 * (q11EdgeS005G007082P02LogY ^ 2)) = q11EdgeS005G007082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 3 q11EdgeS005G007082P02LogP3 q11EdgeS005G007082P02LogP4 q11EdgeS005G007082P02LogP3_exact hBridge19
theorem q11EdgeS005G007082P02LogP5_exact : (q11EdgeS005G007082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P02LogP5 := by
  have hBridge1 : q11EdgeS005G007082P02LogP5 = N3.frac (2915802592266484282606681191073183104036983825717897936418303896090050031761954113424224475104754561004700023449) (1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625) := by simp only [q11EdgeS005G007082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P02LogP4 = N3.frac (148527371091487476990364649424524924983467451883149496784607646953190413866419004310163041) (322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625) := by simp only [q11EdgeS005G007082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge10 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge9.trans hBridge8
  have hInt11 : (322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (148527371091487476990364649424524924983467451883149496784607646953190413866419004310163041 : Int) * (19631415885429329880889 : Int) * (1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625 : Int) = (2915802592266484282606681191073183104036983825717897936418303896090050031761954113424224475104754561004700023449 : Int) * 322924325680173225754347874517915899572658875932569424570886291214004859690903262549062199250390625 * 4239114921347482647783225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P02LogP4 * (q11EdgeS005G007082P02LogY ^ 2)) = N3.frac (2915802592266484282606681191073183104036983825717897936418303896090050031761954113424224475104754561004700023449) (1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2915802592266484282606681191073183104036983825717897936418303896090050031761954113424224475104754561004700023449 : Int) * 1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625 = (2915802592266484282606681191073183104036983825717897936418303896090050031761954113424224475104754561004700023449 : Int) * 1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P02LogP4 * (q11EdgeS005G007082P02LogY ^ 2)) = q11EdgeS005G007082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 4 q11EdgeS005G007082P02LogP4 q11EdgeS005G007082P02LogP5 q11EdgeS005G007082P02LogP4_exact hBridge19
theorem q11EdgeS005G007082P02LogP6_exact : (q11EdgeS005G007082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P02LogP6 := by
  have hBridge1 : q11EdgeS005G007082P02LogP6 = N3.frac (57241333328596278878301237471163124036304298255824698638757295766417526890964126333871822530695571617757792421470298432601534676966161) (5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625) := by simp only [q11EdgeS005G007082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P02LogP5 = N3.frac (2915802592266484282606681191073183104036983825717897936418303896090050031761954113424224475104754561004700023449) (1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625) := by simp only [q11EdgeS005G007082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge10 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge9.trans hBridge8
  have hInt11 : (1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2915802592266484282606681191073183104036983825717897936418303896090050031761954113424224475104754561004700023449 : Int) * (19631415885429329880889 : Int) * (5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625 : Int) = (57241333328596278878301237471163124036304298255824698638757295766417526890964126333871822530695571617757792421470298432601534676966161 : Int) * 1368913327456896394880916628378036017639354144335031193046717664543084300048807135791657687122297721689172016166871572265625 * 4239114921347482647783225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P02LogP5 * (q11EdgeS005G007082P02LogY ^ 2)) = N3.frac (57241333328596278878301237471163124036304298255824698638757295766417526890964126333871822530695571617757792421470298432601534676966161) (5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (57241333328596278878301237471163124036304298255824698638757295766417526890964126333871822530695571617757792421470298432601534676966161 : Int) * 5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625 = (57241333328596278878301237471163124036304298255824698638757295766417526890964126333871822530695571617757792421470298432601534676966161 : Int) * 5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P02LogP5 * (q11EdgeS005G007082P02LogY ^ 2)) = q11EdgeS005G007082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02LogY ^ 2) 5 q11EdgeS005G007082P02LogP5 q11EdgeS005G007082P02LogP6 q11EdgeS005G007082P02LogP5_exact hBridge19
def q11EdgeS005G007082P02LogPositive : QI := ⟨((76530590819 : Rat) / 137438953472), ((612244726555 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P02LogPositive_exact : logPos q11EdgeS005G007082P02LogArgument q11EdgeS005G007082P02LogK = q11EdgeS005G007082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082P02LogArgument q11EdgeS005G007082P02LogK q11EdgeS005G007082P02LogDown q11EdgeS005G007082P02LogUp q11EdgeS005G007082P02LogY q11EdgeS005G007082P02LogH0 q11EdgeS005G007082P02LogP6 q11EdgeS005G007082P02LogPositive
    q11EdgeS005G007082P02LogDown_exact q11EdgeS005G007082P02LogUp_exact q11EdgeS005G007082P02LogY_exact q11EdgeS005G007082P02LogH0_exact q11EdgeS005G007082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P02LogDown = N3.frac (959399473109) (1099511627776) := by simp only [q11EdgeS005G007082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P02LogUp = N3.frac (479699736555) (549755813888) := by simp only [q11EdgeS005G007082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P02LogY = N3.frac (-140112154667) (2058911100885) := by simp only [q11EdgeS005G007082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082P02LogH0 = N3.frac (11729943631336081771714917055749758941028941920769267030781304254473585852761576583706139091406618002925524470218653099407452) (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125) := by simp only [q11EdgeS005G007082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P02LogP6 = N3.frac (57241333328596278878301237471163124036304298255824698638757295766417526890964126333871822530695571617757792421470298432601534676966161) (5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625) := by simp only [q11EdgeS005G007082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (959399473109 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2058911100885 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-140112154667 : Int) * 1 < (0 : Int) * 2058911100885 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G007082P02LogY) = N3.frac (140112154667) (2058911100885) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140112154667) (2058911100885))
  have hInt18 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-140112154667 : Int) * (11729943631336081771714917055749758941028941920769267030781304254473585852761576583706139091406618002925524470218653099407452 : Int) * (24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625 : Int) = (-1643507676308952717056279844346286486393413242526183601837053951554788187668233107371000032452578912213287743053369158372595840676378484 : Int) * 2058911100885 * 11711814023797891378425620042789863706470029901533044651621917796646387900417572161773071323157436063340693916094345673828125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogH0) = N3.frac (-1643507676308952717056279844346286486393413242526183601837053951554788187668233107371000032452578912213287743053369158372595840676378484) (24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1643507676308952717056279844346286486393413242526183601837053951554788187668233107371000032452578912213287743053369158372595840676378484 : Int) * (24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625 : Int) = (-3287015352617905434112559688692572972786826485052367203674107903109576375336466214742000064905157824426575486106738316745191681352756968 : Int) * 1 * 24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogH0)) = N3.frac (-3287015352617905434112559688692572972786826485052367203674107903109576375336466214742000064905157824426575486106738316745191681352756968) (24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11947821818875228954342445634756622857178311192001670815231909772152375487524599203134842797118607808496325890305636949377687676017778747157054018783223876953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (140112154667 : Int) * (57241333328596278878301237471163124036304298255824698638757295766417526890964126333871822530695571617757792421470298432601534676966161 : Int) * (11947821818875228954342445634756622857178311192001670815231909772152375487524599203134842797118607808496325890305636949377687676017778747157054018783223876953125 : Int) = (8020206548681583760197208254777103587361573160297008509312226585098956832246397313639976479373993285599255215501526905535313901840646632357223387 : Int) * 2058911100885 * 5802980912453962119501268976109750349746126548385867082804312145323107558608843778522548182447582446386449334919622944367933792892834149297119140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) = N3.frac (8020206548681583760197208254777103587361573160297008509312226585098956832246397313639976479373993285599255215501526905535313901840646632357223387) (11947821818875228954342445634756622857178311192001670815231909772152375487524599203134842797118607808496325890305636949377687676017778747157054018783223876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2058911100885 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-140112154667 : Int) * (-140112154667 : Int) * (4239114921347482647783225 : Int) = (19631415885429329880889 : Int) * 2058911100885 * 2058911100885 := by decide +kernel
  have hBridge37 : (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) = N3.frac (19631415885429329880889) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G007082P02LogY ^ 2) = (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogY) := pow_two q11EdgeS005G007082P02LogY
  have hBridge39 : (q11EdgeS005G007082P02LogY ^ 2) = N3.frac (19631415885429329880889) (4239114921347482647783225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4239114921347482647783225 - (19631415885429329880889 : Int) * 1) * (4239114921347482647783225 : Int) = (4219483505462053317902336 : Int) * 1 * 4239114921347482647783225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2)) = N3.frac (4219483505462053317902336) (4239114921347482647783225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11947821818875228954342445634756622857178311192001670815231909772152375487524599203134842797118607808496325890305636949377687676017778747157054018783223876953125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4239114921347482647783225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (11892491245535455157415414317149807526379931214941522718957602569863114931597202057096832039654667319676861196696837803680764405366733218098659826073600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4219483505462053317902336 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (8020206548681583760197208254777103587361573160297008509312226585098956832246397313639976479373993285599255215501526905535313901840646632357223387 : Int) * 4239114921347482647783225 * (11892491245535455157415414317149807526379931214941522718957602569863114931597202057096832039654667319676861196696837803680764405366733218098659826073600000000000 : Int) = (8020206548681583760197208254777103587361573160297008509312226585098956832246397313639976479373993285599255215501526905535313901840646632357223387 : Int) * 11947821818875228954342445634756622857178311192001670815231909772152375487524599203134842797118607808496325890305636949377687676017778747157054018783223876953125 * (4219483505462053317902336 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) / ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2))) = N3.frac (8020206548681583760197208254777103587361573160297008509312226585098956832246397313639976479373993285599255215501526905535313901840646632357223387) (11892491245535455157415414317149807526379931214941522718957602569863114931597202057096832039654667319676861196696837803680764405366733218098659826073600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11892491245535455157415414317149807526379931214941522718957602569863114931597202057096832039654667319676861196696837803680764405366733218098659826073600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (8020206548681583760197208254777103587361573160297008509312226585098956832246397313639976479373993285599255215501526905535313901840646632357223387 : Int) * (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 : Int) = (8020206548681583760197208254777103587361573160297008509312226585098956832246397313639976479373993285599255215501526905535313901840646632357223387 : Int) * 1 * 11892491245535455157415414317149807526379931214941522718957602569863114931597202057096832039654667319676861196696837803680764405366733218098659826073600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) / ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2)))) = N3.frac (8020206548681583760197208254777103587361573160297008509312226585098956832246397313639976479373993285599255215501526905535313901840646632357223387) (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G007082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G007082P02LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G007082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((479699736555 : Int) * 1099511627776 - (959399473109 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G007082P02LogUp - q11EdgeS005G007082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (959399473109 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (959399473109 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (959399473109 : Int) = (1 : Int) * 1099511627776 * (959399473109 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P02LogUp - q11EdgeS005G007082P02LogDown) / q11EdgeS005G007082P02LogDown) = N3.frac (1) (959399473109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1189249124553545515741541431714980752637993121494152271895760256986311493159720205709683203965466731967686119669683780368076440536673321809865982607360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3287015352617905434112559688692572972786826485052367203674107903109576375336466214742000064905157824426575486106738316745191681352756968 : Int) * 5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 - (8020206548681583760197208254777103587361573160297008509312226585098956832246397313639976479373993285599255215501526905535313901840646632357223387 : Int) * 24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625) * (1189249124553545515741541431714980752637993121494152271895760256986311493159720205709683203965466731967686119669683780368076440536673321809865982607360000000000 : Int) = (-162111121510580931403709048524142937275406782259875370015415309622781865198704993857323487156535993624189796394945718324335012962514961073539140501143948726879 : Int) * 24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625 * 5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) / ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2))))) = N3.frac (-162111121510580931403709048524142937275406782259875370015415309622781865198704993857323487156535993624189796394945718324335012962514961073539140501143948726879) (1189249124553545515741541431714980752637993121494152271895760256986311493159720205709683203965466731967686119669683780368076440536673321809865982607360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G007082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1189249124553545515741541431714980752637993121494152271895760256986311493159720205709683203965466731967686119669683780368076440536673321809865982607360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-162111121510580931403709048524142937275406782259875370015415309622781865198704993857323487156535993624189796394945718324335012962514961073539140501143948726879 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1189249124553545515741541431714980752637993121494152271895760256986311493159720205709683203965466731967686119669683780368076440536673321809865982607360000000000) * (58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000 : Int) = (32334646296733025920713741187429140446878212170570032282455319028620128669687303773936822946911501012720648398130074953784849026009114803008667296765200419545992950269 : Int) * 1189249124553545515741541431714980752637993121494152271895760256986311493159720205709683203965466731967686119669683780368076440536673321809865982607360000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) / ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2))))) + ((q11EdgeS005G007082P02LogK : Rat) * L2.lo)) = N3.frac (32334646296733025920713741187429140446878212170570032282455319028620128669687303773936822946911501012720648398130074953784849026009114803008667296765200419545992950269) (58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3287015352617905434112559688692572972786826485052367203674107903109576375336466214742000064905157824426575486106738316745191681352756968 : Int) * 5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 + (8020206548681583760197208254777103587361573160297008509312226585098956832246397313639976479373993285599255215501526905535313901840646632357223387 : Int) * 24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625) * (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 : Int) = (-810555607552888616605447879453194291960524357092202126930755954096890701540354771372952942988052688167990233988157393111244061758763734739892021212455029187621 : Int) * 24113583905098098126695943500389199090607315761824269112876744071488188073107487250795123591509700279346788701605631070825201976025390625 * 5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) / ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2))))) = N3.frac (-810555607552888616605447879453194291960524357092202126930755954096890701540354771372952942988052688167990233988157393111244061758763734739892021212455029187621) (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (959399473109 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-810555607552888616605447879453194291960524357092202126930755954096890701540354771372952942988052688167990233988157393111244061758763734739892021212455029187621 : Int) * 959399473109 + (1 : Int) * 5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000) * (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 : Int) = (-810555607546690733669887669552253847854847435008181781528385127788733680885682760505130262993776994105303081556288659967511422884181483884982596777255029187621 : Int) * 5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 * 959399473109 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) / ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2))))) + ((q11EdgeS005G007082P02LogUp - q11EdgeS005G007082P02LogDown) / q11EdgeS005G007082P02LogDown)) = N3.frac (-810555607546690733669887669552253847854847435008181781528385127788733680885682760505130262993776994105303081556288659967511422884181483884982596777255029187621) (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G007082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-810555607546690733669887669552253847854847435008181781528385127788733680885682760505130262993776994105303081556288659967511422884181483884982596777255029187621 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000) * (58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000 : Int) = (32334646296793708765973544104335669412707256930821692168313535688118628732844735512866693359555071081511608519597528716616900515528077111451572452342818398606767656451 : Int) * 5946245622767727578707707158574903763189965607470761359478801284931557465798601028548416019827333659838430598348418901840382202683366609049329913036800000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) / ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2))))) + ((q11EdgeS005G007082P02LogUp - q11EdgeS005G007082P02LogDown) / q11EdgeS005G007082P02LogDown)) + ((q11EdgeS005G007082P02LogK : Rat) * L2.hi)) = N3.frac (32334646296793708765973544104335669412707256930821692168313535688118628732844735512866693359555071081511608519597528716616900515528077111451572452342818398606767656451) (58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (612244726552 : Int) * 58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000 ≤ (32334646296733025920713741187429140446878212170570032282455319028620128669687303773936822946911501012720648398130074953784849026009114803008667296765200419545992950269 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (32334646296733025920713741187429140446878212170570032282455319028620128669687303773936822946911501012720648398130074953784849026009114803008667296765200419545992950269 : Int) * 1099511627776 < ((612244726552 : Int)+1) * 58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) / ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2))))) + ((q11EdgeS005G007082P02LogK : Rat) * L2.lo))) = N3.frac (612244726552) 1099511627776 := root129_rdn_cert (612244726552 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((612244726555 : Int)-1) * 58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000 < (32334646296793708765973544104335669412707256930821692168313535688118628732844735512866693359555071081511608519597528716616900515528077111451572452342818398606767656451 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (32334646296793708765973544104335669412707256930821692168313535688118628732844735512866693359555071081511608519597528716616900515528077111451572452342818398606767656451 : Int) * 1099511627776 ≤ (612244726555 : Int) * 58068804909841089635817452720458044562402007885456653901160168798159740876939463169418125193626305271859673811996278338284982448079752041497362432000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) / ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2))))) + ((q11EdgeS005G007082P02LogUp - q11EdgeS005G007082P02LogDown) / q11EdgeS005G007082P02LogDown)) + ((q11EdgeS005G007082P02LogK : Rat) * L2.hi))) = N3.frac (612244726555) 1099511627776 := root129_rup_cert (612244726555 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G007082P02LogPositive.lo = N3.frac (76530590819) (137438953472) := by simp only [q11EdgeS005G007082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G007082P02LogPositive.hi = N3.frac (612244726555) (1099511627776) := by simp only [q11EdgeS005G007082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (612244726552 : Int) * 137438953472 = (76530590819 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) / ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2))))) + ((q11EdgeS005G007082P02LogK : Rat) * L2.lo))) = q11EdgeS005G007082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (612244726555 : Int) * 1099511627776 = (612244726555 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G007082P02LogY * q11EdgeS005G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P02LogY) * q11EdgeS005G007082P02LogP6) / ((1 : Rat) - (q11EdgeS005G007082P02LogY ^ 2))))) + ((q11EdgeS005G007082P02LogUp - q11EdgeS005G007082P02LogDown) / q11EdgeS005G007082P02LogDown)) + ((q11EdgeS005G007082P02LogK : Rat) * L2.hi))) = q11EdgeS005G007082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G007082P02LogValue : QI := ⟨((76530590819 : Rat) / 137438953472), ((612244726555 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P02LogValue_exact : logI q11EdgeS005G007082P02LogArgument = q11EdgeS005G007082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082P02LogArgument q11EdgeS005G007082P02LogK q11EdgeS005G007082P02LogPositive q11EdgeS005G007082P02LogValue q11EdgeS005G007082P02LogK_exact q11EdgeS005G007082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P02LogArgument = N3.frac (26600558090957902899052953622770199481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (26600558090957902899052953622770199481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P02LogPositive.lo = N3.frac (76530590819) (137438953472) := by simp only [q11EdgeS005G007082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082P02LogPositive.hi = N3.frac (612244726555) (1099511627776) := by simp only [q11EdgeS005G007082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082P02LogValue.lo = N3.frac (76530590819) (137438953472) := by simp only [q11EdgeS005G007082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082P02LogValue.hi = N3.frac (612244726555) (1099511627776) := by simp only [q11EdgeS005G007082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (76530590819 : Int) * 137438953472 = (76530590819 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P02LogPositive.lo = q11EdgeS005G007082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (612244726555 : Int) * 1099511627776 = (612244726555 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082P02LogPositive.hi = q11EdgeS005G007082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082P02AtanMagnitude : Rat := ((2574697958529777941 : Rat) / 4468947137000000000)
def q11EdgeS005G007082P02AtanReduced : Rat := ((2574697958529777941 : Rat) / 4468947137000000000)
def q11EdgeS005G007082P02AtanRatio : Rat := ((680448780059555882 : Rat) / 11512592232529777941)
def q11EdgeS005G007082P02AtanDown : Rat := ((64986349787 : Rat) / 1099511627776)
def q11EdgeS005G007082P02AtanUp : Rat := ((16246587447 : Rat) / 274877906944)
def q11EdgeS005G007082P02AtanIndex : Nat := 2
theorem q11EdgeS005G007082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082P02AtanArgument = q11EdgeS005G007082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082P02AtanArgument = N3.frac (2574697958529777941) (4468947137000000000) := by simp only [q11EdgeS005G007082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4468947137000000000 ≤ (2574697958529777941 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P02AtanMagnitude = N3.frac (2574697958529777941) (4468947137000000000) := by simp only [q11EdgeS005G007082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2574697958529777941 : Int) * 4468947137000000000 = (2574697958529777941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P02AtanArgument = q11EdgeS005G007082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082P02AtanMagnitude = q11EdgeS005G007082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G007082P02AtanMagnitude = N3.frac (2574697958529777941) (4468947137000000000) := by simp only [q11EdgeS005G007082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2574697958529777941 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P02AtanReduced = N3.frac (2574697958529777941) (4468947137000000000) := by simp only [q11EdgeS005G007082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2574697958529777941 : Int) * 4468947137000000000 = (2574697958529777941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P02AtanMagnitude = q11EdgeS005G007082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P02AtanIndex_exact : atIdx q11EdgeS005G007082P02AtanReduced = q11EdgeS005G007082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G007082P02AtanReduced = N3.frac (2574697958529777941) (4468947137000000000) := by simp only [q11EdgeS005G007082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 4468947137000000000 ≤ (2574697958529777941 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 4468947137000000000 ≤ (2574697958529777941 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (2574697958529777941 : Int) * 8 < (5 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G007082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G007082P02AtanIndex]
theorem q11EdgeS005G007082P02AtanRatio_exact : (q11EdgeS005G007082P02AtanReduced - (q11EdgeS005G007082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082P02AtanReduced * ((q11EdgeS005G007082P02AtanIndex : Rat) / 4)) = q11EdgeS005G007082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G007082P02AtanReduced = N3.frac (2574697958529777941) (4468947137000000000) := by simp only [q11EdgeS005G007082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G007082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G007082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G007082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2574697958529777941 : Int) * 2 - (1 : Int) * 4468947137000000000) * (4468947137000000000 : Int) = (340224390029777941 : Int) * 4468947137000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082P02AtanReduced - ((q11EdgeS005G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (340224390029777941) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2574697958529777941 : Int) * (1 : Int) * (8937894274000000000 : Int) = (2574697958529777941 : Int) * 4468947137000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P02AtanReduced * ((q11EdgeS005G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2574697958529777941) (8937894274000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 8937894274000000000 + (2574697958529777941 : Int) * 1) * (8937894274000000000 : Int) = (11512592232529777941 : Int) * 1 * 8937894274000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082P02AtanReduced * ((q11EdgeS005G007082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11512592232529777941) (8937894274000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11512592232529777941 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11512592232529777941 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (340224390029777941 : Int) * 8937894274000000000 * (11512592232529777941 : Int) = (680448780059555882 : Int) * 4468947137000000000 * (11512592232529777941 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082P02AtanReduced - ((q11EdgeS005G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P02AtanReduced * ((q11EdgeS005G007082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (680448780059555882) (11512592232529777941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082P02AtanRatio = N3.frac (680448780059555882) (11512592232529777941) := by simp only [q11EdgeS005G007082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11512592232529777941 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11512592232529777941 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (680448780059555882 : Int) * 11512592232529777941 = (680448780059555882 : Int) * 11512592232529777941 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082P02AtanReduced - ((q11EdgeS005G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P02AtanReduced * ((q11EdgeS005G007082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082P02AtanDown_exact : rdn q11EdgeS005G007082P02AtanRatio = q11EdgeS005G007082P02AtanDown := by
  have hBridge1 : q11EdgeS005G007082P02AtanRatio = N3.frac (680448780059555882) (11512592232529777941) := by simp only [q11EdgeS005G007082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11512592232529777941 : Nat) := by decide +kernel
  have hInt3 : (64986349787 : Int) * 11512592232529777941 ≤ (680448780059555882 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (680448780059555882 : Int) * 1099511627776 < ((64986349787 : Int)+1) * 11512592232529777941 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082P02AtanRatio) = N3.frac (64986349787) 1099511627776 := root129_rdn_cert (64986349787 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64986349787 : Int) * 1099511627776 = (64986349787 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082P02AtanRatio) = q11EdgeS005G007082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082P02AtanUp_exact : rup q11EdgeS005G007082P02AtanRatio = q11EdgeS005G007082P02AtanUp := by
  have hBridge1 : q11EdgeS005G007082P02AtanRatio = N3.frac (680448780059555882) (11512592232529777941) := by simp only [q11EdgeS005G007082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11512592232529777941 : Nat) := by decide +kernel
  have hInt3 : ((64986349788 : Int)-1) * 11512592232529777941 < (680448780059555882 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (680448780059555882 : Int) * 1099511627776 ≤ (64986349788 : Int) * 11512592232529777941 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082P02AtanRatio) = N3.frac (64986349788) 1099511627776 := root129_rup_cert (64986349788 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P02AtanUp = N3.frac (16246587447) (274877906944) := by simp only [q11EdgeS005G007082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64986349788 : Int) * 274877906944 = (16246587447 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082P02AtanRatio) = q11EdgeS005G007082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082P02AtanH0 : Rat := ((8937098639302423190571249707324474965301671541942118440766685877868168174191473449815293389441688321862833403665774849083613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G007082P02AtanH1 : Rat := ((2461906871456974046531661693180419381025597276782117966245084728890892586089351538831858488658379483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G007082P02AtanH2 : Rat := ((1221378029167456527284021237504834477959574933550431970653797906817170404013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G007082P02AtanH3 : Rat := ((144296657117121519116358180283701582107657806944079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G007082P02AtanH4 : Rat := ((13260174984833176087259615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G007082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P02AtanP1 : Rat := ((4223225658638314945369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G007082P02AtanP2 : Rat := ((17835634963781029074741904125085429454546161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G007082P02AtanP3 : Rat := ((75323911217146695039621323096359306263767233525335474227403678409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G007082P02AtanP4 : Rat := ((318109874561248310314782497244727416742921984864425888986625719889332304588350479837921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G007082P02AtanP5 : Rat := ((1343449784513279643832438157096271080526652490413285808493942415279396364388602321077319453148585479089537849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G007082P02AtanP6 : Rat := ((5673691601048597709369843195855129343440520264802972434685496272863031813814362606338097624064370845658659018383594685943892771281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G007082P02AtanH6_exact : hsum (-q11EdgeS005G007082P02AtanDown ^ 2) 6 0 = q11EdgeS005G007082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge8 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (-4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082P02AtanH5_exact : hsum (-q11EdgeS005G007082P02AtanDown ^ 2) 5 1 = q11EdgeS005G007082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge8 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (-4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4223225658638314945369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH6)) = q11EdgeS005G007082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P02AtanDown ^ 2) 5 0 q11EdgeS005G007082P02AtanH6 q11EdgeS005G007082P02AtanH5 q11EdgeS005G007082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70b69b19c32ad6b6 : q11EdgeS005G007082P02AtanH4 = N3.frac (13260174984833176087259615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanH4_exact : hsum (-q11EdgeS005G007082P02AtanDown ^ 2) 4 2 = q11EdgeS005G007082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge8 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (-4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P02AtanH4 = N3.frac (13260174984833176087259615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70b69b19c32ad6b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4223225658638314945369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4223225658638314945369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH5) = N3.frac (-4223225658638314945369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4223225658638314945369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13260174984833176087259615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH5)) = N3.frac (13260174984833176087259615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13260174984833176087259615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13260174984833176087259615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH5)) = q11EdgeS005G007082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P02AtanDown ^ 2) 4 1 q11EdgeS005G007082P02AtanH5 q11EdgeS005G007082P02AtanH4 q11EdgeS005G007082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_17a6aaddfd09dc56 : q11EdgeS005G007082P02AtanH3 = N3.frac (144296657117121519116358180283701582107657806944079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanH3_exact : hsum (-q11EdgeS005G007082P02AtanDown ^ 2) 3 3 = q11EdgeS005G007082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge8 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (-4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P02AtanH3 = N3.frac (144296657117121519116358180283701582107657806944079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17a6aaddfd09dc56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P02AtanH4 = N3.frac (13260174984833176087259615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70b69b19c32ad6b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4223225658638314945369 : Int) * (13260174984833176087259615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-56000711233981397972374022172919548325644972935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH4) = N3.frac (-56000711233981397972374022172919548325644972935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-56000711233981397972374022172919548325644972935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144296657117121519116358180283701582107657806944079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH4)) = N3.frac (144296657117121519116358180283701582107657806944079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144296657117121519116358180283701582107657806944079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144296657117121519116358180283701582107657806944079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH4)) = q11EdgeS005G007082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P02AtanDown ^ 2) 3 2 q11EdgeS005G007082P02AtanH4 q11EdgeS005G007082P02AtanH3 q11EdgeS005G007082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c39537564529857 : q11EdgeS005G007082P02AtanH2 = N3.frac (1221378029167456527284021237504834477959574933550431970653797906817170404013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanH2_exact : hsum (-q11EdgeS005G007082P02AtanDown ^ 2) 2 4 = q11EdgeS005G007082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge8 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (-4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P02AtanH2 = N3.frac (1221378029167456527284021237504834477959574933550431970653797906817170404013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c39537564529857
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P02AtanH3 = N3.frac (144296657117121519116358180283701582107657806944079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17a6aaddfd09dc56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4223225658638314945369 : Int) * (144296657117121519116358180283701582107657806944079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-609397344792762623440786102001610701774281396874393464895038135723020151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH3) = N3.frac (-609397344792762623440786102001610701774281396874393464895038135723020151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-609397344792762623440786102001610701774281396874393464895038135723020151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221378029167456527284021237504834477959574933550431970653797906817170404013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH3)) = N3.frac (1221378029167456527284021237504834477959574933550431970653797906817170404013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221378029167456527284021237504834477959574933550431970653797906817170404013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221378029167456527284021237504834477959574933550431970653797906817170404013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH3)) = q11EdgeS005G007082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P02AtanDown ^ 2) 2 3 q11EdgeS005G007082P02AtanH3 q11EdgeS005G007082P02AtanH2 q11EdgeS005G007082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec0ca34b1c0bf4a6 : q11EdgeS005G007082P02AtanH1 = N3.frac (2461906871456974046531661693180419381025597276782117966245084728890892586089351538831858488658379483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanH1_exact : hsum (-q11EdgeS005G007082P02AtanDown ^ 2) 1 5 = q11EdgeS005G007082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge8 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (-4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P02AtanH1 = N3.frac (2461906871456974046531661693180419381025597276782117966245084728890892586089351538831858488658379483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec0ca34b1c0bf4a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P02AtanH2 = N3.frac (1221378029167456527284021237504834477959574933550431970653797906817170404013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c39537564529857
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4223225658638314945369 : Int) * (1221378029167456527284021237504834477959574933550431970653797906817170404013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5158155031677098634588377445413311340526446539815983043748328143771197187288296444662721753365797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH2) = N3.frac (-5158155031677098634588377445413311340526446539815983043748328143771197187288296444662721753365797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5158155031677098634588377445413311340526446539815983043748328143771197187288296444662721753365797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461906871456974046531661693180419381025597276782117966245084728890892586089351538831858488658379483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH2)) = N3.frac (2461906871456974046531661693180419381025597276782117966245084728890892586089351538831858488658379483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461906871456974046531661693180419381025597276782117966245084728890892586089351538831858488658379483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461906871456974046531661693180419381025597276782117966245084728890892586089351538831858488658379483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH2)) = q11EdgeS005G007082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P02AtanDown ^ 2) 1 4 q11EdgeS005G007082P02AtanH2 q11EdgeS005G007082P02AtanH1 q11EdgeS005G007082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e56f9d7376ad6240 : q11EdgeS005G007082P02AtanH0 = N3.frac (8937098639302423190571249707324474965301671541942118440766685877868168174191473449815293389441688321862833403665774849083613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanH0_exact : hsum (-q11EdgeS005G007082P02AtanDown ^ 2) 0 6 = q11EdgeS005G007082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge8 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (-4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P02AtanH0 = N3.frac (8937098639302423190571249707324474965301671541942118440766685877868168174191473449815293389441688321862833403665774849083613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e56f9d7376ad6240
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P02AtanH1 = N3.frac (2461906871456974046531661693180419381025597276782117966245084728890892586089351538831858488658379483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec0ca34b1c0bf4a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4223225658638314945369 : Int) * (2461906871456974046531661693180419381025597276782117966245084728890892586089351538831858488658379483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-10397188268715072586510223665961179250759030211141031191548792545175836096881289576427759673989264062571087219795215464227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH1) = N3.frac (-10397188268715072586510223665961179250759030211141031191548792545175836096881289576427759673989264062571087219795215464227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-10397188268715072586510223665961179250759030211141031191548792545175836096881289576427759673989264062571087219795215464227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937098639302423190571249707324474965301671541942118440766685877868168174191473449815293389441688321862833403665774849083613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH1)) = N3.frac (8937098639302423190571249707324474965301671541942118440766685877868168174191473449815293389441688321862833403665774849083613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937098639302423190571249707324474965301671541942118440766685877868168174191473449815293389441688321862833403665774849083613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937098639302423190571249707324474965301671541942118440766685877868168174191473449815293389441688321862833403665774849083613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P02AtanDown ^ 2)) * q11EdgeS005G007082P02AtanH1)) = q11EdgeS005G007082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P02AtanDown ^ 2) 0 5 q11EdgeS005G007082P02AtanH1 q11EdgeS005G007082P02AtanH0 q11EdgeS005G007082P02AtanH1_exact hBridge33
theorem q11EdgeS005G007082P02AtanP0_exact : (q11EdgeS005G007082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G007082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_494951a3042e0b50 : q11EdgeS005G007082P02AtanP1 = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanP1_exact : (q11EdgeS005G007082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G007082P02AtanP1 = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_494951a3042e0b50
  have hBridge2 : q11EdgeS005G007082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge10 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4223225658638314945369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P02AtanP0 * (q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4223225658638314945369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4223225658638314945369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P02AtanP0 * (q11EdgeS005G007082P02AtanDown ^ 2)) = q11EdgeS005G007082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02AtanDown ^ 2) 0 q11EdgeS005G007082P02AtanP0 q11EdgeS005G007082P02AtanP1 q11EdgeS005G007082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_547f0295cea445a5 : q11EdgeS005G007082P02AtanP2 = N3.frac (17835634963781029074741904125085429454546161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanP2_exact : (q11EdgeS005G007082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G007082P02AtanP2 = N3.frac (17835634963781029074741904125085429454546161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_547f0295cea445a5
  have hBridge2 : q11EdgeS005G007082P02AtanP1 = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_494951a3042e0b50
  have hBridge3 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge10 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4223225658638314945369 : Int) * (4223225658638314945369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17835634963781029074741904125085429454546161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P02AtanP1 * (q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (17835634963781029074741904125085429454546161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17835634963781029074741904125085429454546161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17835634963781029074741904125085429454546161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P02AtanP1 * (q11EdgeS005G007082P02AtanDown ^ 2)) = q11EdgeS005G007082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02AtanDown ^ 2) 1 q11EdgeS005G007082P02AtanP1 q11EdgeS005G007082P02AtanP2 q11EdgeS005G007082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_75fd9450becd62a1 : q11EdgeS005G007082P02AtanP3 = N3.frac (75323911217146695039621323096359306263767233525335474227403678409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanP3_exact : (q11EdgeS005G007082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G007082P02AtanP3 = N3.frac (75323911217146695039621323096359306263767233525335474227403678409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_75fd9450becd62a1
  have hBridge2 : q11EdgeS005G007082P02AtanP2 = N3.frac (17835634963781029074741904125085429454546161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_547f0295cea445a5
  have hBridge3 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge10 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17835634963781029074741904125085429454546161 : Int) * (4223225658638314945369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (75323911217146695039621323096359306263767233525335474227403678409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P02AtanP2 * (q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (75323911217146695039621323096359306263767233525335474227403678409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75323911217146695039621323096359306263767233525335474227403678409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (75323911217146695039621323096359306263767233525335474227403678409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P02AtanP2 * (q11EdgeS005G007082P02AtanDown ^ 2)) = q11EdgeS005G007082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02AtanDown ^ 2) 2 q11EdgeS005G007082P02AtanP2 q11EdgeS005G007082P02AtanP3 q11EdgeS005G007082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4213880fe2c96fb6 : q11EdgeS005G007082P02AtanP4 = N3.frac (318109874561248310314782497244727416742921984864425888986625719889332304588350479837921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanP4_exact : (q11EdgeS005G007082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G007082P02AtanP4 = N3.frac (318109874561248310314782497244727416742921984864425888986625719889332304588350479837921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4213880fe2c96fb6
  have hBridge2 : q11EdgeS005G007082P02AtanP3 = N3.frac (75323911217146695039621323096359306263767233525335474227403678409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_75fd9450becd62a1
  have hBridge3 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge10 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75323911217146695039621323096359306263767233525335474227403678409 : Int) * (4223225658638314945369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (318109874561248310314782497244727416742921984864425888986625719889332304588350479837921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P02AtanP3 * (q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (318109874561248310314782497244727416742921984864425888986625719889332304588350479837921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (318109874561248310314782497244727416742921984864425888986625719889332304588350479837921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (318109874561248310314782497244727416742921984864425888986625719889332304588350479837921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P02AtanP3 * (q11EdgeS005G007082P02AtanDown ^ 2)) = q11EdgeS005G007082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02AtanDown ^ 2) 3 q11EdgeS005G007082P02AtanP3 q11EdgeS005G007082P02AtanP4 q11EdgeS005G007082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_096aa7dd4fe49f83 : q11EdgeS005G007082P02AtanP5 = N3.frac (1343449784513279643832438157096271080526652490413285808493942415279396364388602321077319453148585479089537849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanP5_exact : (q11EdgeS005G007082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G007082P02AtanP5 = N3.frac (1343449784513279643832438157096271080526652490413285808493942415279396364388602321077319453148585479089537849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_096aa7dd4fe49f83
  have hBridge2 : q11EdgeS005G007082P02AtanP4 = N3.frac (318109874561248310314782497244727416742921984864425888986625719889332304588350479837921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4213880fe2c96fb6
  have hBridge3 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge10 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (318109874561248310314782497244727416742921984864425888986625719889332304588350479837921 : Int) * (4223225658638314945369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1343449784513279643832438157096271080526652490413285808493942415279396364388602321077319453148585479089537849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P02AtanP4 * (q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (1343449784513279643832438157096271080526652490413285808493942415279396364388602321077319453148585479089537849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1343449784513279643832438157096271080526652490413285808493942415279396364388602321077319453148585479089537849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1343449784513279643832438157096271080526652490413285808493942415279396364388602321077319453148585479089537849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P02AtanP4 * (q11EdgeS005G007082P02AtanDown ^ 2)) = q11EdgeS005G007082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02AtanDown ^ 2) 4 q11EdgeS005G007082P02AtanP4 q11EdgeS005G007082P02AtanP5 q11EdgeS005G007082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e33276e3e9ccc08d : q11EdgeS005G007082P02AtanP6 = N3.frac (5673691601048597709369843195855129343440520264802972434685496272863031813814362606338097624064370845658659018383594685943892771281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanP6_exact : (q11EdgeS005G007082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G007082P02AtanP6 = N3.frac (5673691601048597709369843195855129343440520264802972434685496272863031813814362606338097624064370845658659018383594685943892771281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e33276e3e9ccc08d
  have hBridge2 : q11EdgeS005G007082P02AtanP5 = N3.frac (1343449784513279643832438157096271080526652490413285808493942415279396364388602321077319453148585479089537849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_096aa7dd4fe49f83
  have hBridge3 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64986349787 : Int) * (64986349787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4223225658638314945369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P02AtanDown ^ 2) = (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanDown) := pow_two q11EdgeS005G007082P02AtanDown
  have hBridge10 : (q11EdgeS005G007082P02AtanDown ^ 2) = N3.frac (4223225658638314945369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1343449784513279643832438157096271080526652490413285808493942415279396364388602321077319453148585479089537849 : Int) * (4223225658638314945369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5673691601048597709369843195855129343440520264802972434685496272863031813814362606338097624064370845658659018383594685943892771281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P02AtanP5 * (q11EdgeS005G007082P02AtanDown ^ 2)) = N3.frac (5673691601048597709369843195855129343440520264802972434685496272863031813814362606338097624064370845658659018383594685943892771281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5673691601048597709369843195855129343440520264802972434685496272863031813814362606338097624064370845658659018383594685943892771281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5673691601048597709369843195855129343440520264802972434685496272863031813814362606338097624064370845658659018383594685943892771281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P02AtanP5 * (q11EdgeS005G007082P02AtanDown ^ 2)) = q11EdgeS005G007082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P02AtanDown ^ 2) 5 q11EdgeS005G007082P02AtanP5 q11EdgeS005G007082P02AtanP6 q11EdgeS005G007082P02AtanP5_exact hBridge19
def q11EdgeS005G007082P02AtanSeries : QI := ⟨((9127707205330752480621901940045849209121367952820913402912010858281482596821303579362176606915772909182228099907263429602649788023007904036806709792903125159773 : Rat) / (45045 * 2 ^ 520)), ((9127707205471374199248559107414444474139690246084210756554750910964404077156986268392458008649235345783049090241926227521148791437082248167979534457353651466403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G007082P02AtanShifted : QI := ⟨((7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G007082P02AtanPositive : QI := ⟨((7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G007082P02AtanValue : QI := ⟨((71837096437 : Rat) / 137438953472), ((287348385749 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a40938c18438244e : q11EdgeS005G007082P02AtanSeries.lo = N3.frac (9127707205330752480621901940045849209121367952820913402912010858281482596821303579362176606915772909182228099907263429602649788023007904036806709792903125159773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de911e58b560a1b5 : q11EdgeS005G007082P02AtanSeries.hi = N3.frac (9127707205471374199248559107414444474139690246084210756554750910964404077156986268392458008649235345783049090241926227521148791437082248167979534457353651466403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanSeries_exact : atser q11EdgeS005G007082P02AtanRatio = q11EdgeS005G007082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082P02AtanRatio q11EdgeS005G007082P02AtanDown q11EdgeS005G007082P02AtanUp q11EdgeS005G007082P02AtanH0 q11EdgeS005G007082P02AtanP6 q11EdgeS005G007082P02AtanSeries
    q11EdgeS005G007082P02AtanDown_exact q11EdgeS005G007082P02AtanUp_exact q11EdgeS005G007082P02AtanH0_exact q11EdgeS005G007082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P02AtanDown = N3.frac (64986349787) (1099511627776) := by simp only [q11EdgeS005G007082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P02AtanUp = N3.frac (16246587447) (274877906944) := by simp only [q11EdgeS005G007082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P02AtanH0 = N3.frac (8937098639302423190571249707324474965301671541942118440766685877868168174191473449815293389441688321862833403665774849083613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e56f9d7376ad6240
  have hBridge7 : q11EdgeS005G007082P02AtanP6 = N3.frac (5673691601048597709369843195855129343440520264802972434685496272863031813814362606338097624064370845658659018383594685943892771281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e33276e3e9ccc08d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (64986349787 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G007082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (64986349787 : Int) * (8937098639302423190571249707324474965301671541942118440766685877868168174191473449815293389441688321862833403665774849083613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (580789418254629019139163793825909706001219114800434150299446888915893938840948239522620246748286369924411131005531812382934810827740431 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanH0) = N3.frac (580789418254629019139163793825909706001219114800434150299446888915893938840948239522620246748286369924411131005531812382934810827740431) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64986349787 : Int) * (5673691601048597709369843195855129343440520264802972434685496272863031813814362606338097624064370845658659018383594685943892771281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (368712506969308226726955597275183384090953303957747831277790672123961781393849227019940595381600832380058605374038347603184227890887854067147 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanP6) = N3.frac (368712506969308226726955597275183384090953303957747831277790672123961781393849227019940595381600832380058605374038347603184227890887854067147) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (368712506969308226726955597275183384090953303957747831277790672123961781393849227019940595381600832380058605374038347603184227890887854067147 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (368712506969308226726955597275183384090953303957747831277790672123961781393849227019940595381600832380058605374038347603184227890887854067147 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanP6) / (13 : Rat)) = N3.frac (368712506969308226726955597275183384090953303957747831277790672123961781393849227019940595381600832380058605374038347603184227890887854067147) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((580789418254629019139163793825909706001219114800434150299446888915893938840948239522620246748286369924411131005531812382934810827740431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (368712506969308226726955597275183384090953303957747831277790672123961781393849227019940595381600832380058605374038347603184227890887854067147 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9127707205330752480621901940045849209121367952820913402912010858281482596821303579362176606915772909182228099907263429602649788023007904036806709792903125159773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanH0) - ((q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanP6) / (13 : Rat))) = N3.frac (9127707205330752480621901940045849209121367952820913402912010858281482596821303579362176606915772909182228099907263429602649788023007904036806709792903125159773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((580789418254629019139163793825909706001219114800434150299446888915893938840948239522620246748286369924411131005531812382934810827740431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (368712506969308226726955597275183384090953303957747831277790672123961781393849227019940595381600832380058605374038347603184227890887854067147 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9127707205330755035799575237351860426923657069841765153218407285473953351910661398417321666290916157370554094401031823408785030108756794103505993645731810488483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanH0) + ((q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanP6) / (13 : Rat))) = N3.frac (9127707205330755035799575237351860426923657069841765153218407285473953351910661398417321666290916157370554094401031823408785030108756794103505993645731810488483) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((16246587447 : Int) * 1099511627776 - (64986349787 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G007082P02AtanUp - q11EdgeS005G007082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9127707205330755035799575237351860426923657069841765153218407285473953351910661398417321666290916157370554094401031823408785030108756794103505993645731810488483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9127707205471374199248559107414444474139690246084210756554750910964404077156986268392458008649235345783049090241926227521148791437082248167979534457353651466403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanH0) + ((q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P02AtanUp - q11EdgeS005G007082P02AtanDown)) = N3.frac (9127707205471374199248559107414444474139690246084210756554750910964404077156986268392458008649235345783049090241926227521148791437082248167979534457353651466403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G007082P02AtanSeries.lo = N3.frac (9127707205330752480621901940045849209121367952820913402912010858281482596821303579362176606915772909182228099907263429602649788023007904036806709792903125159773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a40938c18438244e
  have hBridge52 : q11EdgeS005G007082P02AtanSeries.hi = N3.frac (9127707205471374199248559107414444474139690246084210756554750910964404077156986268392458008649235345783049090241926227521148791437082248167979534457353651466403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de911e58b560a1b5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9127707205330752480621901940045849209121367952820913402912010858281482596821303579362176606915772909182228099907263429602649788023007904036806709792903125159773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9127707205330752480621901940045849209121367952820913402912010858281482596821303579362176606915772909182228099907263429602649788023007904036806709792903125159773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanH0) - ((q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanP6) / (13 : Rat))) = q11EdgeS005G007082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9127707205471374199248559107414444474139690246084210756554750910964404077156986268392458008649235345783049090241926227521148791437082248167979534457353651466403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9127707205471374199248559107414444474139690246084210756554750910964404077156986268392458008649235345783049090241926227521148791437082248167979534457353651466403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanH0) + ((q11EdgeS005G007082P02AtanDown * q11EdgeS005G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P02AtanUp - q11EdgeS005G007082P02AtanDown)) = q11EdgeS005G007082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6301630020509a09 : q11EdgeS005G007082P02AtanShifted.lo = N3.frac (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_909ed9b9cf838f44 : q11EdgeS005G007082P02AtanShifted.hi = N3.frac (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanShifted_exact : atanS q11EdgeS005G007082P02AtanReduced = q11EdgeS005G007082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082P02AtanReduced q11EdgeS005G007082P02AtanRatio q11EdgeS005G007082P02AtanIndex q11EdgeS005G007082P02AtanSeries q11EdgeS005G007082P02AtanShifted
    q11EdgeS005G007082P02AtanIndex_exact q11EdgeS005G007082P02AtanRatio_exact q11EdgeS005G007082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P02AtanSeries.lo = N3.frac (9127707205330752480621901940045849209121367952820913402912010858281482596821303579362176606915772909182228099907263429602649788023007904036806709792903125159773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a40938c18438244e
  have hBridge9 : q11EdgeS005G007082P02AtanSeries.hi = N3.frac (9127707205471374199248559107414444474139690246084210756554750910964404077156986268392458008649235345783049090241926227521148791437082248167979534457353651466403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de911e58b560a1b5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9127707205330752480621901940045849209121367952820913402912010858281482596821303579362176606915772909182228099907263429602649788023007904036806709792903125159773 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G007082P02AtanSeries.lo) = N3.frac (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9127707205471374199248559107414444474139690246084210756554750910964404077156986268392458008649235345783049090241926227521148791437082248167979534457353651466403 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G007082P02AtanSeries.hi) = N3.frac (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082P02AtanShifted.lo = N3.frac (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6301630020509a09
  have hBridge21 : q11EdgeS005G007082P02AtanShifted.hi = N3.frac (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_909ed9b9cf838f44
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G007082P02AtanSeries.lo) = q11EdgeS005G007082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G007082P02AtanSeries.hi) = q11EdgeS005G007082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4249012487c94ef9 : q11EdgeS005G007082P02AtanPositive.lo = N3.frac (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acd099f9222edfc7 : q11EdgeS005G007082P02AtanPositive.hi = N3.frac (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P02AtanPositive_exact : atanP q11EdgeS005G007082P02AtanMagnitude = q11EdgeS005G007082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082P02AtanMagnitude q11EdgeS005G007082P02AtanReduced q11EdgeS005G007082P02AtanShifted q11EdgeS005G007082P02AtanPositive
    q11EdgeS005G007082P02AtanReduced_exact q11EdgeS005G007082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P02AtanMagnitude = N3.frac (2574697958529777941) (4468947137000000000) := by simp only [q11EdgeS005G007082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2574697958529777941 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P02AtanShifted.lo = N3.frac (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6301630020509a09
  have hBridge10 : q11EdgeS005G007082P02AtanShifted.hi = N3.frac (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_909ed9b9cf838f44
  have hBridge11 : q11EdgeS005G007082P02AtanPositive.lo = N3.frac (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4249012487c94ef9
  have hBridge12 : q11EdgeS005G007082P02AtanPositive.hi = N3.frac (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acd099f9222edfc7
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G007082P02AtanShifted.lo = q11EdgeS005G007082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G007082P02AtanShifted.hi = q11EdgeS005G007082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G007082P02AtanValue_exact : atanI q11EdgeS005G007082P02AtanArgument = q11EdgeS005G007082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082P02AtanArgument q11EdgeS005G007082P02AtanMagnitude q11EdgeS005G007082P02AtanPositive q11EdgeS005G007082P02AtanValue
    q11EdgeS005G007082P02AtanMagnitude_exact q11EdgeS005G007082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P02AtanArgument = N3.frac (2574697958529777941) (4468947137000000000) := by simp only [q11EdgeS005G007082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4468947137000000000 ≤ (2574697958529777941 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P02AtanPositive.lo = N3.frac (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4249012487c94ef9
  have hBridge10 : q11EdgeS005G007082P02AtanPositive.hi = N3.frac (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acd099f9222edfc7
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (574696771496 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7883564840306526038518183042108613542675800124431626726246379233590342897455265699301301263189128936929060684733351421248534472809778683093154801374919225124392176848667148288 rfl
  have hInt13 : (7706964420764402576431832898986095302129153654821900445754345157624182600697415009140969298583270448162287860296775949452625744002665750055034881571143302818605362023958507213 : Int) * 1099511627776 < ((574696771496 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6861423152961645014956229947251306838484063971969358617981106733998691788449590833170388867692906338957108383919242918612484659301162069915563551151424966875607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS005G007082P02AtanPositive.lo) = N3.frac (574696771496) 1099511627776 := root129_rdn_cert (574696771496 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((574696771498 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1576766557263441465625769479805996285179733768796492253147277492298014425255212436588819122780607150720562101585002635067622637106739763435420642891594401286031576263406125055 rfl
  have hInt17 : (1541392884155562661716978563528849136306339194900434472092662299904627762289194028826518974883919717398775918842830310590082933063903453579967431343509783618547784031839939031 : Int) * 1099511627776 ≤ (574696771498 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1372231041390192745069113118065987791052239050483704815698219701219792511925758869905518903395799904456671712145516232904581189315448387166323027613674437113968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS005G007082P02AtanPositive.hi) = N3.frac (574696771498) 1099511627776 := root129_rup_cert (574696771498 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082P02AtanValue.lo = N3.frac (71837096437) (137438953472) := by simp only [q11EdgeS005G007082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082P02AtanValue.hi = N3.frac (287348385749) (549755813888) := by simp only [q11EdgeS005G007082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (574696771496 : Int) * 137438953472 = (71837096437 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082P02AtanPositive.lo) = q11EdgeS005G007082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (574696771498 : Int) * 549755813888 = (287348385749 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082P02AtanPositive.hi) = q11EdgeS005G007082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082P02 : EV := ⟨⟨((134612364523 : Rat) / 1099511627776), ((134612364527 : Rat) / 1099511627776)⟩, ⟨((76530590819 : Rat) / 274877906944), ((612244726555 : Rat) / 2199023255552)⟩, ⟨((71837096437 : Rat) / 137438953472), ((287348385749 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G007082P02AtU_exact : edge q11EdgeS005G007082P02U q11EdgeS005G007082Y = q11EdgeS005G007082P02 := by
  refine q11Edge082_exact q11EdgeS005G007082P02U q11EdgeS005G007082Y q11EdgeS005G007082P02LogArgument q11EdgeS005G007082P02AtanArgument q11EdgeS005G007082P02LogValue q11EdgeS005G007082P02AtanValue q11EdgeS005G007082P02
    q11EdgeS005G007082P02LogArgument_exact q11EdgeS005G007082P02AtanArgument_exact q11EdgeS005G007082P02LogValue_exact q11EdgeS005G007082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P02U = N3.frac (2574697958529777941) (3904186467964045000) := by simp only [q11EdgeS005G007082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 3904186467964045000 ≤ (2574697958529777941 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082P02LogValue.lo = N3.frac (76530590819) (137438953472) := by simp only [q11EdgeS005G007082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082P02LogValue.hi = N3.frac (612244726555) (1099511627776) := by simp only [q11EdgeS005G007082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (76530590819 : Int) * (274877906944 : Int) = (76530590819 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.lo) = N3.frac (76530590819) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (612244726555 : Int) * (2199023255552 : Int) = (612244726555 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.hi) = N3.frac (612244726555) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082P02AtanValue.lo = N3.frac (71837096437) (137438953472) := by simp only [q11EdgeS005G007082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082P02AtanValue.hi = N3.frac (287348385749) (549755813888) := by simp only [q11EdgeS005G007082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((76530590819 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-198347316125 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.lo) - (1 : Rat)) = N3.frac (-198347316125) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8585396837064358389182627840 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2574697958529777941 : Int) * (-198347316125 : Int) * (8585396837064358389182627840 : Int) = (-4085475439255184043916628789 : Int) * 3904186467964045000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.lo) - (1 : Rat))) = N3.frac (-4085475439255184043916628789) (8585396837064358389182627840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1676835319739132497887232 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (71837096437 : Int) * (1676835319739132497887232 : Int) = (1003238082664137658965625 : Int) * 780837293592809 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082P02AtanValue.lo) = N3.frac (1003238082664137658965625) (1676835319739132497887232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8585396837064358389182627840 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1676835319739132497887232 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8585396837064358389182627840 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-4085475439255184043916628789 : Int) * 1676835319739132497887232 + (1003238082664137658965625 : Int) * 8585396837064358389182627840) * (8585396837064358389182627840 : Int) = (1051103543985200769987371211 : Int) * 8585396837064358389182627840 * 1676835319739132497887232 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P02AtanValue.lo)) = N3.frac (1051103543985200769987371211) (8585396837064358389182627840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((612244726555 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1586778528997 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1586778528997) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2574697958529777941 : Int) * (-1586778528997 : Int) * (8585396837064358389182627840000 : Int) = (-4085475439247459950041039455177 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.hi) - (1 : Rat))) = N3.frac (-4085475439247459950041039455177) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6707341278956529991548928 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (287348385749 : Int) * (6707341278956529991548928 : Int) = (4012952330670516095665625 : Int) * 780837293592809 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082P02AtanValue.hi) = N3.frac (4012952330670516095665625) (6707341278956529991548928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6707341278956529991548928 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-4085475439247459950041039455177 : Int) * 6707341278956529991548928 + (4012952330670516095665625 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (1051103544010800652410960544823 : Int) * 8585396837064358389182627840000 * 6707341278956529991548928 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P02AtanValue.hi)) = N3.frac (1051103544010800652410960544823) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8585396837064358389182627840 : Nat) := by decide +kernel
  have hInt79 : (134612364523 : Int) * 8585396837064358389182627840 ≤ (1051103543985200769987371211 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1051103543985200769987371211 : Int) * 1099511627776 < ((134612364523 : Int)+1) * 8585396837064358389182627840 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P02AtanValue.lo))) = N3.frac (134612364523) 1099511627776 := root129_rdn_cert (134612364523 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt83 : ((134612364527 : Int)-1) * 8585396837064358389182627840000 < (1051103544010800652410960544823 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1051103544010800652410960544823 : Int) * 1099511627776 ≤ (134612364527 : Int) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P02AtanValue.hi))) = N3.frac (134612364527) 1099511627776 := root129_rup_cert (134612364527 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082P02.g.lo = N3.frac (134612364523) (1099511627776) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (134612364523 : Int) * 1099511627776 = (134612364523 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P02AtanValue.lo))) = q11EdgeS005G007082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082P02.g.hi = N3.frac (134612364527) (1099511627776) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (134612364527 : Int) * 1099511627776 = (134612364527 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P02AtanValue.hi))) = q11EdgeS005G007082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082P02.l.lo = N3.frac (76530590819) (274877906944) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (76530590819 : Int) * 274877906944 = (76530590819 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.lo) = q11EdgeS005G007082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082P02.l.hi = N3.frac (612244726555) (2199023255552) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (612244726555 : Int) * 2199023255552 = (612244726555 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P02LogValue.hi) = q11EdgeS005G007082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082P02.a.lo = N3.frac (71837096437) (137438953472) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (71837096437 : Int) * 137438953472 = (71837096437 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082P02AtanValue.lo = q11EdgeS005G007082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082P02.a.hi = N3.frac (287348385749) (549755813888) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (287348385749 : Int) * 549755813888 = (287348385749 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082P02AtanValue.hi = q11EdgeS005G007082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082P02_exact : edge (q11EdgeS005G007082X - pinnedEdge 2) q11EdgeS005G007082Y = q11EdgeS005G007082P02 := by
  rw [q11EdgeS005G007082P02U_exact]
  exact q11EdgeS005G007082P02AtU_exact

end Li2Lean.P0.Q11Data
end
