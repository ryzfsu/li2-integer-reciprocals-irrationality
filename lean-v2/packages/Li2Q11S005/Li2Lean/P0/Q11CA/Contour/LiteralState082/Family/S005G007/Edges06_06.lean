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

def q11EdgeS005G007082P06U : Rat := ((622604724547755441 : Rat) / 3904186467964045000)
def q11EdgeS005G007082P06LogArgument : Rat := ((20359125156329683195626642591145104481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082P06AtanArgument : Rat := ((622604724547755441 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082P06U_exact : q11EdgeS005G007082X - pinnedEdge 6 = q11EdgeS005G007082P06U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 32 - (32 : Int) * 3904186467964045000) * (3904186467964045000 : Int) = (622604724547755441 : Int) * 3904186467964045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X - pinnedEdge 6) = N3.frac (622604724547755441) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082P06U = N3.frac (622604724547755441) (3904186467964045000) := by simp only [q11EdgeS005G007082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (622604724547755441 : Int) * 3904186467964045000 = (622604724547755441 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X - pinnedEdge 6) = q11EdgeS005G007082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082P06LogArgument_exact : q11EdgeS005G007082P06U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082P06LogArgument := by
  have hBridge1 : q11EdgeS005G007082P06U = N3.frac (622604724547755441) (3904186467964045000) := by simp only [q11EdgeS005G007082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (622604724547755441 : Int) * (622604724547755441 : Int) * (15242671976633564975087412762025000000 : Int) = (387636643029186426626642591145104481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P06U * q11EdgeS005G007082P06U) = N3.frac (387636643029186426626642591145104481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06U ^ 2) = (q11EdgeS005G007082P06U * q11EdgeS005G007082P06U) := pow_two q11EdgeS005G007082P06U
  have hBridge8 : (q11EdgeS005G007082P06U ^ 2) = N3.frac (387636643029186426626642591145104481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((387636643029186426626642591145104481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (20359125156329683195626642591145104481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082P06U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (20359125156329683195626642591145104481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082P06LogArgument = N3.frac (20359125156329683195626642591145104481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20359125156329683195626642591145104481 : Int) * 15242671976633564975087412762025000000 = (20359125156329683195626642591145104481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082P06U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082P06AtanArgument_exact : q11EdgeS005G007082P06U / q11EdgeS005G007082Y = q11EdgeS005G007082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G007082P06U = N3.frac (622604724547755441) (3904186467964045000) := by simp only [q11EdgeS005G007082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (622604724547755441 : Int) * 780837293592809 * (4468947137000000000 : Int) = (622604724547755441 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P06U / q11EdgeS005G007082Y) = N3.frac (622604724547755441) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082P06AtanArgument = N3.frac (622604724547755441) (4468947137000000000) := by simp only [q11EdgeS005G007082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (622604724547755441 : Int) * 4468947137000000000 = (622604724547755441 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P06U / q11EdgeS005G007082Y) = q11EdgeS005G007082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082P06LogK : Int := 1
def q11EdgeS005G007082P06LogDown : Rat := ((734290381471 : Rat) / 1099511627776)
def q11EdgeS005G007082P06LogUp : Rat := ((22946574421 : Rat) / 34359738368)
def q11EdgeS005G007082P06LogY : Rat := ((-365221246305 : Rat) / 1833802009247)
theorem q11EdgeS005G007082P06LogK_exact : logRed q11EdgeS005G007082P06LogArgument = q11EdgeS005G007082P06LogK := by
  have hBridge1 : q11EdgeS005G007082P06LogArgument = N3.frac (20359125156329683195626642591145104481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (5613607863394322879468567653088933921 : Int) * 20359125156329683195626642591145104481 + (-7497907535148748979524672264763582338 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082P06LogArgument.num = (20359125156329683195626642591145104481 : Int) ∧ q11EdgeS005G007082P06LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (5613607863394322879468567653088933921) (-7497907535148748979524672264763582338) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 20359125156329683195626642591145104481 := by decide +kernel
  have hInt6 : (20359125156329683195626642591145104481 : Nat) < 2 ^ (123 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 20359125156329683195626642591145104481 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 15242671976633564975087412762025000000 := by decide +kernel
  have hInt9 : (15242671976633564975087412762025000000 : Nat) < 2 ^ (123 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 15242671976633564975087412762025000000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20359125156329683195626642591145104481 : Int) * 1 * (15242671976633564975087412762025000000 : Int) = (20359125156329683195626642591145104481 : Int) * 15242671976633564975087412762025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P06LogArgument / pow2z (0 : Int)) = N3.frac (20359125156329683195626642591145104481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 15242671976633564975087412762025000000 < (20359125156329683195626642591145104481 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G007082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (123 : Int) - 123 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 20359125156329683195626642591145104481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G007082P06LogArgument (0) he hBridge42
theorem q11EdgeS005G007082P06LogDown_exact : rdn (q11EdgeS005G007082P06LogArgument / pow2z q11EdgeS005G007082P06LogK) = q11EdgeS005G007082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P06LogArgument = N3.frac (20359125156329683195626642591145104481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20359125156329683195626642591145104481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (20359125156329683195626642591145104481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P06LogArgument / pow2z q11EdgeS005G007082P06LogK) = N3.frac (20359125156329683195626642591145104481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : (734290381471 : Int) * 30485343953267129950174825524050000000 ≤ (20359125156329683195626642591145104481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (20359125156329683195626642591145104481 : Int) * 1099511627776 < ((734290381471 : Int)+1) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082P06LogArgument / pow2z q11EdgeS005G007082P06LogK)) = N3.frac (734290381471) 1099511627776 := root129_rdn_cert (734290381471 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P06LogDown = N3.frac (734290381471) (1099511627776) := by simp only [q11EdgeS005G007082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (734290381471 : Int) * 1099511627776 = (734290381471 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082P06LogArgument / pow2z q11EdgeS005G007082P06LogK)) = q11EdgeS005G007082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P06LogUp_exact : rup (q11EdgeS005G007082P06LogArgument / pow2z q11EdgeS005G007082P06LogK) = q11EdgeS005G007082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P06LogArgument = N3.frac (20359125156329683195626642591145104481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20359125156329683195626642591145104481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (20359125156329683195626642591145104481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P06LogArgument / pow2z q11EdgeS005G007082P06LogK) = N3.frac (20359125156329683195626642591145104481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : ((734290381472 : Int)-1) * 30485343953267129950174825524050000000 < (20359125156329683195626642591145104481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (20359125156329683195626642591145104481 : Int) * 1099511627776 ≤ (734290381472 : Int) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082P06LogArgument / pow2z q11EdgeS005G007082P06LogK)) = N3.frac (734290381472) 1099511627776 := root129_rup_cert (734290381472 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P06LogUp = N3.frac (22946574421) (34359738368) := by simp only [q11EdgeS005G007082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (734290381472 : Int) * 34359738368 = (22946574421 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082P06LogArgument / pow2z q11EdgeS005G007082P06LogK)) = q11EdgeS005G007082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P06LogY_exact : logCoordinate q11EdgeS005G007082P06LogDown = q11EdgeS005G007082P06LogY := by
  have hBridge1 : q11EdgeS005G007082P06LogDown = N3.frac (734290381471) (1099511627776) := by simp only [q11EdgeS005G007082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((734290381471 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365221246305 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082P06LogDown - (1 : Rat)) = N3.frac (-365221246305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((734290381471 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833802009247 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P06LogDown + (1 : Rat)) = N3.frac (1833802009247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-365221246305 : Int) * 1099511627776 * (1833802009247 : Int) = (-365221246305 : Int) * 1099511627776 * (1833802009247 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082P06LogDown - (1 : Rat)) / (q11EdgeS005G007082P06LogDown + (1 : Rat))) = N3.frac (-365221246305) (1833802009247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082P06LogDown = ((q11EdgeS005G007082P06LogDown - (1 : Rat)) / (q11EdgeS005G007082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082P06LogDown = N3.frac (-365221246305) (1833802009247) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-365221246305 : Int) * 1833802009247 = (-365221246305 : Int) * 1833802009247 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082P06LogDown = q11EdgeS005G007082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082P06LogH0 : Rat := ((33562818592683150495078565329521576204623861138598279516423612183748928840297634724506454422134405118411683420375591006414748 : Rat) / 33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773)
def q11EdgeS005G007082P06LogH1 : Rat := ((10088346978466131819962334189556598259191214270550106848256694814595997889372056657479493395238068717 : Rat) / 29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591)
def q11EdgeS005G007082P06LogH2 : Rat := ((3013836913929821381237966447324832476411226581713696077246316520844859047008 : Rat) / 14641156907511624747941076096173777832147923464398348621650307089227302665665)
def q11EdgeS005G007082P06LogH3 : Rat := ((128357059703877015040626021425196631175085703499191 : Rat) / 870764073032303644483940471709272508131389853708237)
def q11EdgeS005G007082P06LogH4 : Rat := ((38191606929074874293954324 : Rat) / 332920151102715093077193891)
def q11EdgeS005G007082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P06LogP1 : Rat := ((133386558752577476153025 : Rat) / 3362829809118334273507009)
def q11EdgeS005G007082P06LogP2 : Rat := ((17791974055854802911131029688756912553216650625 : Rat) / 11308624325094852525765460671548993612095972126081)
def q11EdgeS005G007082P06LogP3 : Rat := ((2373210192725610838819455364412719708102129500131827901992300461890625 : Rat) / 38028978980549674669976821029022799564020580427008697718572226205785201729)
def q11EdgeS005G007082P06LogP4 : Rat := ((316554340804210405459694189872473509737239743851058872861795377618814458964402528743312890625 : Rat) / 127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561)
def q11EdgeS005G007082P06LogP5 : Rat := ((42224094178064244759770220835045270851590473093242976168252013389427042858404411135421283510186782815772017587890625 : Rat) / 430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049)
def q11EdgeS005G007082P06LogP6 : Rat := ((5632126618856730940750512526838954643436202358008425046982508747110344835681019122809607240334951651664008747964403377324597717949462890625 : Rat) / 1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441)
theorem q11EdgeS005G007082P06LogH6_exact : hsum (q11EdgeS005G007082P06LogY ^ 2) 6 0 = q11EdgeS005G007082P06LogH6 := by
  have hBridge1 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge8 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082P06LogH5_exact : hsum (q11EdgeS005G007082P06LogY ^ 2) 5 1 = q11EdgeS005G007082P06LogH5 := by
  have hBridge1 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge8 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133386558752577476153025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3362829809118334273507009 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH6)) = q11EdgeS005G007082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 5 0 q11EdgeS005G007082P06LogH6 q11EdgeS005G007082P06LogH5 q11EdgeS005G007082P06LogH6_exact hBridge32
theorem q11EdgeS005G007082P06LogH4_exact : hsum (q11EdgeS005G007082P06LogY ^ 2) 4 2 = q11EdgeS005G007082P06LogH4 := by
  have hBridge1 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge8 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P06LogH4 = N3.frac (38191606929074874293954324) (332920151102715093077193891) := by simp only [q11EdgeS005G007082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (36991127900301677008577099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133386558752577476153025 : Int) * (1 : Int) * (36991127900301677008577099 : Int) = (133386558752577476153025 : Int) * 3362829809118334273507009 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH5) = N3.frac (133386558752577476153025) (36991127900301677008577099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36991127900301677008577099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (332920151102715093077193891 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 36991127900301677008577099 + (133386558752577476153025 : Int) * 9) * (332920151102715093077193891 : Int) = (38191606929074874293954324 : Int) * 9 * 36991127900301677008577099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH5)) = N3.frac (38191606929074874293954324) (332920151102715093077193891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332920151102715093077193891 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (332920151102715093077193891 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38191606929074874293954324 : Int) * 332920151102715093077193891 = (38191606929074874293954324 : Int) * 332920151102715093077193891 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH5)) = q11EdgeS005G007082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 4 1 q11EdgeS005G007082P06LogH5 q11EdgeS005G007082P06LogH4 q11EdgeS005G007082P06LogH5_exact hBridge32
theorem q11EdgeS005G007082P06LogH3_exact : hsum (q11EdgeS005G007082P06LogY ^ 2) 3 3 = q11EdgeS005G007082P06LogH3 := by
  have hBridge1 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge8 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P06LogH3 = N3.frac (128357059703877015040626021425196631175085703499191) (870764073032303644483940471709272508131389853708237) := by simp only [q11EdgeS005G007082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P06LogH4 = N3.frac (38191606929074874293954324) (332920151102715093077193891) := by simp only [q11EdgeS005G007082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (332920151102715093077193891 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (124394867576043377783420067387038929733055693386891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133386558752577476153025 : Int) * (38191606929074874293954324 : Int) * (124394867576043377783420067387038929733055693386891 : Int) = (566027446833376751029422005451100206004287158900 : Int) * 3362829809118334273507009 * 332920151102715093077193891 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH4) = N3.frac (566027446833376751029422005451100206004287158900) (124394867576043377783420067387038929733055693386891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (124394867576043377783420067387038929733055693386891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (870764073032303644483940471709272508131389853708237 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 124394867576043377783420067387038929733055693386891 + (566027446833376751029422005451100206004287158900 : Int) * 7) * (870764073032303644483940471709272508131389853708237 : Int) = (128357059703877015040626021425196631175085703499191 : Int) * 7 * 124394867576043377783420067387038929733055693386891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH4)) = N3.frac (128357059703877015040626021425196631175085703499191) (870764073032303644483940471709272508131389853708237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (870764073032303644483940471709272508131389853708237 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (870764073032303644483940471709272508131389853708237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128357059703877015040626021425196631175085703499191 : Int) * 870764073032303644483940471709272508131389853708237 = (128357059703877015040626021425196631175085703499191 : Int) * 870764073032303644483940471709272508131389853708237 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH4)) = q11EdgeS005G007082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 3 2 q11EdgeS005G007082P06LogH4 q11EdgeS005G007082P06LogH3 q11EdgeS005G007082P06LogH4_exact hBridge32
theorem q11EdgeS005G007082P06LogH2_exact : hsum (q11EdgeS005G007082P06LogY ^ 2) 2 4 = q11EdgeS005G007082P06LogH2 := by
  have hBridge1 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge8 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P06LogH2 = N3.frac (3013836913929821381237966447324832476411226581713696077246316520844859047008) (14641156907511624747941076096173777832147923464398348621650307089227302665665) := by simp only [q11EdgeS005G007082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P06LogH3 = N3.frac (128357059703877015040626021425196631175085703499191) (870764073032303644483940471709272508131389853708237) := by simp only [q11EdgeS005G007082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (870764073032303644483940471709272508131389853708237 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2928231381502324949588215219234755566429584692879669724330061417845460533133 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133386558752577476153025 : Int) * (128357059703877015040626021425196631175085703499191 : Int) * (2928231381502324949588215219234755566429584692879669724330061417845460533133 : Int) = (17121106485499286329950245618015381996328377766805270583251020599879702775 : Int) * 3362829809118334273507009 * 870764073032303644483940471709272508131389853708237 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH3) = N3.frac (17121106485499286329950245618015381996328377766805270583251020599879702775) (2928231381502324949588215219234755566429584692879669724330061417845460533133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2928231381502324949588215219234755566429584692879669724330061417845460533133 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14641156907511624747941076096173777832147923464398348621650307089227302665665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2928231381502324949588215219234755566429584692879669724330061417845460533133 + (17121106485499286329950245618015381996328377766805270583251020599879702775 : Int) * 5) * (14641156907511624747941076096173777832147923464398348621650307089227302665665 : Int) = (3013836913929821381237966447324832476411226581713696077246316520844859047008 : Int) * 5 * 2928231381502324949588215219234755566429584692879669724330061417845460533133 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH3)) = N3.frac (3013836913929821381237966447324832476411226581713696077246316520844859047008) (14641156907511624747941076096173777832147923464398348621650307089227302665665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14641156907511624747941076096173777832147923464398348621650307089227302665665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14641156907511624747941076096173777832147923464398348621650307089227302665665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3013836913929821381237966447324832476411226581713696077246316520844859047008 : Int) * 14641156907511624747941076096173777832147923464398348621650307089227302665665 = (3013836913929821381237966447324832476411226581713696077246316520844859047008 : Int) * 14641156907511624747941076096173777832147923464398348621650307089227302665665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH3)) = q11EdgeS005G007082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 2 3 q11EdgeS005G007082P06LogH3 q11EdgeS005G007082P06LogH2 q11EdgeS005G007082P06LogH3_exact hBridge32
theorem q11EdgeS005G007082P06LogH1_exact : hsum (q11EdgeS005G007082P06LogY ^ 2) 1 5 = q11EdgeS005G007082P06LogH1 := by
  have hBridge1 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge8 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P06LogH1 = N3.frac (10088346978466131819962334189556598259191214270550106848256694814595997889372056657479493395238068717) (29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591) := by simp only [q11EdgeS005G007082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P06LogH2 = N3.frac (3013836913929821381237966447324832476411226581713696077246316520844859047008) (14641156907511624747941076096173777832147923464398348621650307089227302665665) := by simp only [q11EdgeS005G007082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14641156907511624747941076096173777832147923464398348621650307089227302665665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9847143777711779676470175349573501555319538931081005694355684389592455933341636469535895066752229197 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133386558752577476153025 : Int) * (3013836913929821381237966447324832476411226581713696077246316520844859047008 : Int) * (9847143777711779676470175349573501555319538931081005694355684389592455933341636469535895066752229197 : Int) = (80401066918117381164052946661032234623891779823033717967003475001180652010140062647866109495279840 : Int) * 3362829809118334273507009 * 14641156907511624747941076096173777832147923464398348621650307089227302665665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH2) = N3.frac (80401066918117381164052946661032234623891779823033717967003475001180652010140062647866109495279840) (9847143777711779676470175349573501555319538931081005694355684389592455933341636469535895066752229197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9847143777711779676470175349573501555319538931081005694355684389592455933341636469535895066752229197 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9847143777711779676470175349573501555319538931081005694355684389592455933341636469535895066752229197 + (80401066918117381164052946661032234623891779823033717967003475001180652010140062647866109495279840 : Int) * 3) * (29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591 : Int) = (10088346978466131819962334189556598259191214270550106848256694814595997889372056657479493395238068717 : Int) * 3 * 9847143777711779676470175349573501555319538931081005694355684389592455933341636469535895066752229197 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH2)) = N3.frac (10088346978466131819962334189556598259191214270550106848256694814595997889372056657479493395238068717) (29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10088346978466131819962334189556598259191214270550106848256694814595997889372056657479493395238068717 : Int) * 29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591 = (10088346978466131819962334189556598259191214270550106848256694814595997889372056657479493395238068717 : Int) * 29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH2)) = q11EdgeS005G007082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 1 4 q11EdgeS005G007082P06LogH2 q11EdgeS005G007082P06LogH1 q11EdgeS005G007082P06LogH2_exact hBridge32
theorem q11EdgeS005G007082P06LogH0_exact : hsum (q11EdgeS005G007082P06LogY ^ 2) 0 6 = q11EdgeS005G007082P06LogH0 := by
  have hBridge1 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge8 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P06LogH0 = N3.frac (33562818592683150495078565329521576204623861138598279516423612183748928840297634724506454422134405118411683420375591006414748) (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773) := by simp only [q11EdgeS005G007082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P06LogH1 = N3.frac (10088346978466131819962334189556598259191214270550106848256694814595997889372056657479493395238068717) (29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591) := by simp only [q11EdgeS005G007082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (133386558752577476153025 : Int) * (10088346978466131819962334189556598259191214270550106848256694814595997889372056657479493395238068717 : Int) * (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 : Int) = (448549962319853383549696193373664629725684800598058601579901642972558934388009398070225593603537402628613912320241252472975 : Int) * 3362829809118334273507009 * 29541431333135339029410526048720504665958616793243017083067053168777367800024909408607685200256687591 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH1) = N3.frac (448549962319853383549696193373664629725684800598058601579901642972558934388009398070225593603537402628613912320241252472975) (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 + (448549962319853383549696193373664629725684800598058601579901642972558934388009398070225593603537402628613912320241252472975 : Int) * 1) * (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 : Int) = (33562818592683150495078565329521576204623861138598279516423612183748928840297634724506454422134405118411683420375591006414748 : Int) * 1 * 33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH1)) = N3.frac (33562818592683150495078565329521576204623861138598279516423612183748928840297634724506454422134405118411683420375591006414748) (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33562818592683150495078565329521576204623861138598279516423612183748928840297634724506454422134405118411683420375591006414748 : Int) * 33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 = (33562818592683150495078565329521576204623861138598279516423612183748928840297634724506454422134405118411683420375591006414748 : Int) * 33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P06LogY ^ 2) * q11EdgeS005G007082P06LogH1)) = q11EdgeS005G007082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 0 5 q11EdgeS005G007082P06LogH1 q11EdgeS005G007082P06LogH0 q11EdgeS005G007082P06LogH1_exact hBridge32
theorem q11EdgeS005G007082P06LogP0_exact : (q11EdgeS005G007082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P06LogP0 := by
  have hBridge1 : q11EdgeS005G007082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082P06LogP1_exact : (q11EdgeS005G007082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P06LogP1 := by
  have hBridge1 : q11EdgeS005G007082P06LogP1 = N3.frac (133386558752577476153025) (3362829809118334273507009) := by simp only [q11EdgeS005G007082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge10 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (133386558752577476153025 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1 * 3362829809118334273507009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P06LogP0 * (q11EdgeS005G007082P06LogY ^ 2)) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (133386558752577476153025 : Int) * 3362829809118334273507009 = (133386558752577476153025 : Int) * 3362829809118334273507009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P06LogP0 * (q11EdgeS005G007082P06LogY ^ 2)) = q11EdgeS005G007082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 0 q11EdgeS005G007082P06LogP0 q11EdgeS005G007082P06LogP1 q11EdgeS005G007082P06LogP0_exact hBridge19
theorem q11EdgeS005G007082P06LogP2_exact : (q11EdgeS005G007082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P06LogP2 := by
  have hBridge1 : q11EdgeS005G007082P06LogP2 = N3.frac (17791974055854802911131029688756912553216650625) (11308624325094852525765460671548993612095972126081) := by simp only [q11EdgeS005G007082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P06LogP1 = N3.frac (133386558752577476153025) (3362829809118334273507009) := by simp only [q11EdgeS005G007082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge10 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge9.trans hBridge8
  have hInt11 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11308624325094852525765460671548993612095972126081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (133386558752577476153025 : Int) * (133386558752577476153025 : Int) * (11308624325094852525765460671548993612095972126081 : Int) = (17791974055854802911131029688756912553216650625 : Int) * 3362829809118334273507009 * 3362829809118334273507009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P06LogP1 * (q11EdgeS005G007082P06LogY ^ 2)) = N3.frac (17791974055854802911131029688756912553216650625) (11308624325094852525765460671548993612095972126081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11308624325094852525765460671548993612095972126081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11308624325094852525765460671548993612095972126081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17791974055854802911131029688756912553216650625 : Int) * 11308624325094852525765460671548993612095972126081 = (17791974055854802911131029688756912553216650625 : Int) * 11308624325094852525765460671548993612095972126081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P06LogP1 * (q11EdgeS005G007082P06LogY ^ 2)) = q11EdgeS005G007082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 1 q11EdgeS005G007082P06LogP1 q11EdgeS005G007082P06LogP2 q11EdgeS005G007082P06LogP1_exact hBridge19
theorem q11EdgeS005G007082P06LogP3_exact : (q11EdgeS005G007082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P06LogP3 := by
  have hBridge1 : q11EdgeS005G007082P06LogP3 = N3.frac (2373210192725610838819455364412719708102129500131827901992300461890625) (38028978980549674669976821029022799564020580427008697718572226205785201729) := by simp only [q11EdgeS005G007082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P06LogP2 = N3.frac (17791974055854802911131029688756912553216650625) (11308624325094852525765460671548993612095972126081) := by simp only [q11EdgeS005G007082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge10 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge9.trans hBridge8
  have hInt11 : (11308624325094852525765460671548993612095972126081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38028978980549674669976821029022799564020580427008697718572226205785201729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17791974055854802911131029688756912553216650625 : Int) * (133386558752577476153025 : Int) * (38028978980549674669976821029022799564020580427008697718572226205785201729 : Int) = (2373210192725610838819455364412719708102129500131827901992300461890625 : Int) * 11308624325094852525765460671548993612095972126081 * 3362829809118334273507009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P06LogP2 * (q11EdgeS005G007082P06LogY ^ 2)) = N3.frac (2373210192725610838819455364412719708102129500131827901992300461890625) (38028978980549674669976821029022799564020580427008697718572226205785201729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38028978980549674669976821029022799564020580427008697718572226205785201729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38028978980549674669976821029022799564020580427008697718572226205785201729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2373210192725610838819455364412719708102129500131827901992300461890625 : Int) * 38028978980549674669976821029022799564020580427008697718572226205785201729 = (2373210192725610838819455364412719708102129500131827901992300461890625 : Int) * 38028978980549674669976821029022799564020580427008697718572226205785201729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P06LogP2 * (q11EdgeS005G007082P06LogY ^ 2)) = q11EdgeS005G007082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 2 q11EdgeS005G007082P06LogP2 q11EdgeS005G007082P06LogP3 q11EdgeS005G007082P06LogP2_exact hBridge19
theorem q11EdgeS005G007082P06LogP4_exact : (q11EdgeS005G007082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P06LogP4 := by
  have hBridge1 : q11EdgeS005G007082P06LogP4 = N3.frac (316554340804210405459694189872473509737239743851058872861795377618814458964402528743312890625) (127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561) := by simp only [q11EdgeS005G007082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P06LogP3 = N3.frac (2373210192725610838819455364412719708102129500131827901992300461890625) (38028978980549674669976821029022799564020580427008697718572226205785201729) := by simp only [q11EdgeS005G007082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge10 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge9.trans hBridge8
  have hInt11 : (38028978980549674669976821029022799564020580427008697718572226205785201729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2373210192725610838819455364412719708102129500131827901992300461890625 : Int) * (133386558752577476153025 : Int) * (127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561 : Int) = (316554340804210405459694189872473509737239743851058872861795377618814458964402528743312890625 : Int) * 38028978980549674669976821029022799564020580427008697718572226205785201729 * 3362829809118334273507009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P06LogP3 * (q11EdgeS005G007082P06LogY ^ 2)) = N3.frac (316554340804210405459694189872473509737239743851058872861795377618814458964402528743312890625) (127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (316554340804210405459694189872473509737239743851058872861795377618814458964402528743312890625 : Int) * 127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561 = (316554340804210405459694189872473509737239743851058872861795377618814458964402528743312890625 : Int) * 127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P06LogP3 * (q11EdgeS005G007082P06LogY ^ 2)) = q11EdgeS005G007082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 3 q11EdgeS005G007082P06LogP3 q11EdgeS005G007082P06LogP4 q11EdgeS005G007082P06LogP3_exact hBridge19
theorem q11EdgeS005G007082P06LogP5_exact : (q11EdgeS005G007082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P06LogP5 := by
  have hBridge1 : q11EdgeS005G007082P06LogP5 = N3.frac (42224094178064244759770220835045270851590473093242976168252013389427042858404411135421283510186782815772017587890625) (430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049) := by simp only [q11EdgeS005G007082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P06LogP4 = N3.frac (316554340804210405459694189872473509737239743851058872861795377618814458964402528743312890625) (127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561) := by simp only [q11EdgeS005G007082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge10 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge9.trans hBridge8
  have hInt11 : (127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (316554340804210405459694189872473509737239743851058872861795377618814458964402528743312890625 : Int) * (133386558752577476153025 : Int) * (430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049 : Int) = (42224094178064244759770220835045270851590473093242976168252013389427042858404411135421283510186782815772017587890625 : Int) * 127884984126127008785326952591863656562591414689363710316307589475226700433008265838128507360418561 * 3362829809118334273507009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P06LogP4 * (q11EdgeS005G007082P06LogY ^ 2)) = N3.frac (42224094178064244759770220835045270851590473093242976168252013389427042858404411135421283510186782815772017587890625) (430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42224094178064244759770220835045270851590473093242976168252013389427042858404411135421283510186782815772017587890625 : Int) * 430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049 = (42224094178064244759770220835045270851590473093242976168252013389427042858404411135421283510186782815772017587890625 : Int) * 430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P06LogP4 * (q11EdgeS005G007082P06LogY ^ 2)) = q11EdgeS005G007082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 4 q11EdgeS005G007082P06LogP4 q11EdgeS005G007082P06LogP5 q11EdgeS005G007082P06LogP4_exact hBridge19
theorem q11EdgeS005G007082P06LogP6_exact : (q11EdgeS005G007082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P06LogP6 := by
  have hBridge1 : q11EdgeS005G007082P06LogP6 = N3.frac (5632126618856730940750512526838954643436202358008425046982508747110344835681019122809607240334951651664008747964403377324597717949462890625) (1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441) := by simp only [q11EdgeS005G007082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P06LogP5 = N3.frac (42224094178064244759770220835045270851590473093242976168252013389427042858404411135421283510186782815772017587890625) (430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049) := by simp only [q11EdgeS005G007082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge10 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge9.trans hBridge8
  have hInt11 : (430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42224094178064244759770220835045270851590473093242976168252013389427042858404411135421283510186782815772017587890625 : Int) * (133386558752577476153025 : Int) * (1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441 : Int) = (5632126618856730940750512526838954643436202358008425046982508747110344835681019122809607240334951651664008747964403377324597717949462890625 : Int) * 430055436757964897552322975794128721751924368025976894997970266763329479297527601642028945825076204101078824779939607194049 * 3362829809118334273507009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P06LogP5 * (q11EdgeS005G007082P06LogY ^ 2)) = N3.frac (5632126618856730940750512526838954643436202358008425046982508747110344835681019122809607240334951651664008747964403377324597717949462890625) (1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5632126618856730940750512526838954643436202358008425046982508747110344835681019122809607240334951651664008747964403377324597717949462890625 : Int) * 1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441 = (5632126618856730940750512526838954643436202358008425046982508747110344835681019122809607240334951651664008747964403377324597717949462890625 : Int) * 1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P06LogP5 * (q11EdgeS005G007082P06LogY ^ 2)) = q11EdgeS005G007082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06LogY ^ 2) 5 q11EdgeS005G007082P06LogP5 q11EdgeS005G007082P06LogP6 q11EdgeS005G007082P06LogP5_exact hBridge19
def q11EdgeS005G007082P06LogPositive : QI := ⟨((318232045239 : Rat) / 1099511627776), ((318232048793 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P06LogPositive_exact : logPos q11EdgeS005G007082P06LogArgument q11EdgeS005G007082P06LogK = q11EdgeS005G007082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082P06LogArgument q11EdgeS005G007082P06LogK q11EdgeS005G007082P06LogDown q11EdgeS005G007082P06LogUp q11EdgeS005G007082P06LogY q11EdgeS005G007082P06LogH0 q11EdgeS005G007082P06LogP6 q11EdgeS005G007082P06LogPositive
    q11EdgeS005G007082P06LogDown_exact q11EdgeS005G007082P06LogUp_exact q11EdgeS005G007082P06LogY_exact q11EdgeS005G007082P06LogH0_exact q11EdgeS005G007082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P06LogDown = N3.frac (734290381471) (1099511627776) := by simp only [q11EdgeS005G007082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P06LogUp = N3.frac (22946574421) (34359738368) := by simp only [q11EdgeS005G007082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P06LogY = N3.frac (-365221246305) (1833802009247) := by simp only [q11EdgeS005G007082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082P06LogH0 = N3.frac (33562818592683150495078565329521576204623861138598279516423612183748928840297634724506454422134405118411683420375591006414748) (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773) := by simp only [q11EdgeS005G007082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P06LogP6 = N3.frac (5632126618856730940750512526838954643436202358008425046982508747110344835681019122809607240334951651664008747964403377324597717949462890625) (1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441) := by simp only [q11EdgeS005G007082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (734290381471 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833802009247 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-365221246305 : Int) * 1 < (0 : Int) * 1833802009247 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G007082P06LogY) = N3.frac (365221246305) (1833802009247) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365221246305) (1833802009247))
  have hInt18 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-365221246305 : Int) * (33562818592683150495078565329521576204623861138598279516423612183748928840297634724506454422134405118411683420375591006414748 : Int) * (60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931 : Int) = (-12257854435928366377786471398539233070840758268780119985716984358078766458262260461227892610068606015566086120862678578563743514292506140 : Int) * 1833802009247 * 33114268630363297111528869136147911574898176338000220914843710540776369905909625326436228828530867715783069508055349753941773 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogH0) = N3.frac (-12257854435928366377786471398539233070840758268780119985716984358078766458262260461227892610068606015566086120862678578563743514292506140) (60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-12257854435928366377786471398539233070840758268780119985716984358078766458262260461227892610068606015566086120862678578563743514292506140 : Int) * (60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931 : Int) = (-24515708871856732755572942797078466141681516537560239971433968716157532916524520922455785220137212031132172241725357157127487028585012280 : Int) * 1 * 60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogH0)) = N3.frac (-24515708871856732755572942797078466141681516537560239971433968716157532916524520922455785220137212031132172241725357157127487028585012280) (60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2652050411514930547067475716248086774586684148443421854505153815071027934478092454249747892315088420305766576926049507501665698361058722853025539758476460560927 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (365221246305 : Int) * (5632126618856730940750512526838954643436202358008425046982508747110344835681019122809607240334951651664008747964403377324597717949462890625 : Int) * (2652050411514930547067475716248086774586684148443421854505153815071027934478092454249747892315088420305766576926049507501665698361058722853025539758476460560927 : Int) = (2056972303086420988418957297119637776899136712948016793349130024155204208245742237465062609542682707872647502043982033242240755082261705919410400390625 : Int) * 1833802009247 * 1446203242303088973341076070242674156235338507502580254372497250460270988619254762775642681668315632177766152604395618703011236880706758645224589441 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) = N3.frac (2056972303086420988418957297119637776899136712948016793349130024155204208245742237465062609542682707872647502043982033242240755082261705919410400390625) (2652050411514930547067475716248086774586684148443421854505153815071027934478092454249747892315088420305766576926049507501665698361058722853025539758476460560927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1833802009247 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-365221246305 : Int) * (-365221246305 : Int) * (3362829809118334273507009 : Int) = (133386558752577476153025 : Int) * 1833802009247 * 1833802009247 := by decide +kernel
  have hBridge37 : (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) = N3.frac (133386558752577476153025) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G007082P06LogY ^ 2) = (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogY) := pow_two q11EdgeS005G007082P06LogY
  have hBridge39 : (q11EdgeS005G007082P06LogY ^ 2) = N3.frac (133386558752577476153025) (3362829809118334273507009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3362829809118334273507009 - (133386558752577476153025 : Int) * 1) * (3362829809118334273507009 : Int) = (3229443250365756797353984 : Int) * 1 * 3362829809118334273507009 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2)) = N3.frac (3229443250365756797353984) (3362829809118334273507009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2652050411514930547067475716248086774586684148443421854505153815071027934478092454249747892315088420305766576926049507501665698361058722853025539758476460560927 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3362829809118334273507009 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2546856899470061683831642242188197592441207502753042117603142574269602367692758312444606913802892951409413568619695586249823934616490022633293431149330119524352 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3229443250365756797353984 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2056972303086420988418957297119637776899136712948016793349130024155204208245742237465062609542682707872647502043982033242240755082261705919410400390625 : Int) * 3362829809118334273507009 * (2546856899470061683831642242188197592441207502753042117603142574269602367692758312444606913802892951409413568619695586249823934616490022633293431149330119524352 : Int) = (2056972303086420988418957297119637776899136712948016793349130024155204208245742237465062609542682707872647502043982033242240755082261705919410400390625 : Int) * 2652050411514930547067475716248086774586684148443421854505153815071027934478092454249747892315088420305766576926049507501665698361058722853025539758476460560927 * (3229443250365756797353984 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) / ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2))) = N3.frac (2056972303086420988418957297119637776899136712948016793349130024155204208245742237465062609542682707872647502043982033242240755082261705919410400390625) (2546856899470061683831642242188197592441207502753042117603142574269602367692758312444606913802892951409413568619695586249823934616490022633293431149330119524352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2546856899470061683831642242188197592441207502753042117603142574269602367692758312444606913802892951409413568619695586249823934616490022633293431149330119524352 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1273428449735030841915821121094098796220603751376521058801571287134801183846379156222303456901446475704706784309847793124911967308245011316646715574665059762176 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2056972303086420988418957297119637776899136712948016793349130024155204208245742237465062609542682707872647502043982033242240755082261705919410400390625 : Int) * (1273428449735030841915821121094098796220603751376521058801571287134801183846379156222303456901446475704706784309847793124911967308245011316646715574665059762176 : Int) = (2056972303086420988418957297119637776899136712948016793349130024155204208245742237465062609542682707872647502043982033242240755082261705919410400390625 : Int) * 1 * 2546856899470061683831642242188197592441207502753042117603142574269602367692758312444606913802892951409413568619695586249823934616490022633293431149330119524352 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) / ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2)))) = N3.frac (2056972303086420988418957297119637776899136712948016793349130024155204208245742237465062609542682707872647502043982033242240755082261705919410400390625) (1273428449735030841915821121094098796220603751376521058801571287134801183846379156222303456901446475704706784309847793124911967308245011316646715574665059762176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G007082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G007082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G007082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((22946574421 : Int) * 1099511627776 - (734290381471 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G007082P06LogUp - q11EdgeS005G007082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (734290381471 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (734290381471 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (734290381471 : Int) = (1 : Int) * 1099511627776 * (734290381471 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P06LogUp - q11EdgeS005G007082P06LogDown) / q11EdgeS005G007082P06LogDown) = N3.frac (1) (734290381471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1273428449735030841915821121094098796220603751376521058801571287134801183846379156222303456901446475704706784309847793124911967308245011316646715574665059762176 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-24515708871856732755572942797078466141681516537560239971433968716157532916524520922455785220137212031132172241725357157127487028585012280 : Int) * 1273428449735030841915821121094098796220603751376521058801571287134801183846379156222303456901446475704706784309847793124911967308245011316646715574665059762176 - (2056972303086420988418957297119637776899136712948016793349130024155204208245742237465062609542682707872647502043982033242240755082261705919410400390625 : Int) * 60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931) * (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 : Int) = (-39586045430461681200840371460019636551551754095594872839849881391703459107246219495671649424360727363891817882323428403055926369759192722812165306827152903539885 : Int) * 60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931 * 1273428449735030841915821121094098796220603751376521058801571287134801183846379156222303456901446475704706784309847793124911967308245011316646715574665059762176 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) / ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2))))) = N3.frac (-39586045430461681200840371460019636551551754095594872839849881391703459107246219495671649424360727363891817882323428403055926369759192722812165306827152903539885) (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G007082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-39586045430461681200840371460019636551551754095594872839849881391703459107246219495671649424360727363891817882323428403055926369759192722812165306827152903539885 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552) * (46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000 : Int) = (13532544001147764119586178875521942151735477670083526862358162345708742788611260584530472327668053666950312537617150222894348413166839066621103787219281459417045897823802771567 : Int) * 98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) / ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2))))) + ((q11EdgeS005G007082P06LogK : Rat) * L2.lo)) = N3.frac (13532544001147764119586178875521942151735477670083526862358162345708742788611260584530472327668053666950312537617150222894348413166839066621103787219281459417045897823802771567) (46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1273428449735030841915821121094098796220603751376521058801571287134801183846379156222303456901446475704706784309847793124911967308245011316646715574665059762176 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-24515708871856732755572942797078466141681516537560239971433968716157532916524520922455785220137212031132172241725357157127487028585012280 : Int) * 1273428449735030841915821121094098796220603751376521058801571287134801183846379156222303456901446475704706784309847793124911967308245011316646715574665059762176 + (2056972303086420988418957297119637776899136712948016793349130024155204208245742237465062609542682707872647502043982033242240755082261705919410400390625 : Int) * 60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931) * (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 : Int) = (-39586045113687946525531539243500212795127536453127819045855295215937435387344771425827344854741085494318680869935713088282693250454116440143862595237951243383635 : Int) * 60725012349105116994685271669913765443831163898060917711570268876656580056755975262815714691773370256363358197856960230465750385645574931 * 1273428449735030841915821121094098796220603751376521058801571287134801183846379156222303456901446475704706784309847793124911967308245011316646715574665059762176 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) / ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2))))) = N3.frac (-39586045113687946525531539243500212795127536453127819045855295215937435387344771425827344854741085494318680869935713088282693250454116440143862595237951243383635) (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (734290381471 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-39586045113687946525531539243500212795127536453127819045855295215937435387344771425827344854741085494318680869935713088282693250454116440143862595237951243383635 : Int) * 734290381471 + (1 : Int) * 98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552) * (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 : Int) = (-39586045113554410811182174705972698146738337129110426521624748006011321356941614091213854813086619702586951797042385851494198330018495053517585663563960865616723 : Int) * 98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 * 734290381471 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) / ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2))))) + ((q11EdgeS005G007082P06LogUp - q11EdgeS005G007082P06LogDown) / q11EdgeS005G007082P06LogDown)) = N3.frac (-39586045113554410811182174705972698146738337129110426521624748006011321356941614091213854813086619702586951797042385851494198330018495053517585663563960865616723) (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G007082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-39586045113554410811182174705972698146738337129110426521624748006011321356941614091213854813086619702586951797042385851494198330018495053517585663563960865616723 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552) * (46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000 : Int) = (13532544152260926346146891091268123534697196798124170518866665246093707670428280234783374502822872610133249898124378087250861656905278602413072068367203452574691980272404117393 : Int) * 98053990629597374827518226324245607308986488855992121527720989109379691156171195029117366181411378629262422391858280070618221482734865871381797099249209601687552 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) / ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2))))) + ((q11EdgeS005G007082P06LogUp - q11EdgeS005G007082P06LogDown) / q11EdgeS005G007082P06LogDown)) + ((q11EdgeS005G007082P06LogK : Rat) * L2.hi)) = N3.frac (13532544152260926346146891091268123534697196798124170518866665246093707670428280234783374502822872610133249898124378087250861656905278602413072068367203452574691980272404117393) (46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (318232045239 : Int) * 46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000 ≤ (13532544001147764119586178875521942151735477670083526862358162345708742788611260584530472327668053666950312537617150222894348413166839066621103787219281459417045897823802771567 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (13532544001147764119586178875521942151735477670083526862358162345708742788611260584530472327668053666950312537617150222894348413166839066621103787219281459417045897823802771567 : Int) * 1099511627776 < ((318232045239 : Int)+1) * 46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) / ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2))))) + ((q11EdgeS005G007082P06LogK : Rat) * L2.lo))) = N3.frac (318232045239) 1099511627776 := root129_rdn_cert (318232045239 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((318232048793 : Int)-1) * 46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000 < (13532544152260926346146891091268123534697196798124170518866665246093707670428280234783374502822872610133249898124378087250861656905278602413072068367203452574691980272404117393 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (13532544152260926346146891091268123534697196798124170518866665246093707670428280234783374502822872610133249898124378087250861656905278602413072068367203452574691980272404117393 : Int) * 1099511627776 ≤ (318232048793 : Int) * 46755786242293059743651497995493701605313534191127835048542494349183888986669156565245326128678979220038615413598194155987845174186165748301409291863064576000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) / ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2))))) + ((q11EdgeS005G007082P06LogUp - q11EdgeS005G007082P06LogDown) / q11EdgeS005G007082P06LogDown)) + ((q11EdgeS005G007082P06LogK : Rat) * L2.hi))) = N3.frac (318232048793) 1099511627776 := root129_rup_cert (318232048793 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G007082P06LogPositive.lo = N3.frac (318232045239) (1099511627776) := by simp only [q11EdgeS005G007082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G007082P06LogPositive.hi = N3.frac (318232048793) (1099511627776) := by simp only [q11EdgeS005G007082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (318232045239 : Int) * 1099511627776 = (318232045239 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) / ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2))))) + ((q11EdgeS005G007082P06LogK : Rat) * L2.lo))) = q11EdgeS005G007082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (318232048793 : Int) * 1099511627776 = (318232048793 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G007082P06LogY * q11EdgeS005G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P06LogY) * q11EdgeS005G007082P06LogP6) / ((1 : Rat) - (q11EdgeS005G007082P06LogY ^ 2))))) + ((q11EdgeS005G007082P06LogUp - q11EdgeS005G007082P06LogDown) / q11EdgeS005G007082P06LogDown)) + ((q11EdgeS005G007082P06LogK : Rat) * L2.hi))) = q11EdgeS005G007082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G007082P06LogValue : QI := ⟨((318232045239 : Rat) / 1099511627776), ((318232048793 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P06LogValue_exact : logI q11EdgeS005G007082P06LogArgument = q11EdgeS005G007082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082P06LogArgument q11EdgeS005G007082P06LogK q11EdgeS005G007082P06LogPositive q11EdgeS005G007082P06LogValue q11EdgeS005G007082P06LogK_exact q11EdgeS005G007082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P06LogArgument = N3.frac (20359125156329683195626642591145104481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (20359125156329683195626642591145104481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P06LogPositive.lo = N3.frac (318232045239) (1099511627776) := by simp only [q11EdgeS005G007082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082P06LogPositive.hi = N3.frac (318232048793) (1099511627776) := by simp only [q11EdgeS005G007082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082P06LogValue.lo = N3.frac (318232045239) (1099511627776) := by simp only [q11EdgeS005G007082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082P06LogValue.hi = N3.frac (318232048793) (1099511627776) := by simp only [q11EdgeS005G007082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (318232045239 : Int) * 1099511627776 = (318232045239 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P06LogPositive.lo = q11EdgeS005G007082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (318232048793 : Int) * 1099511627776 = (318232048793 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082P06LogPositive.hi = q11EdgeS005G007082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082P06AtanMagnitude : Rat := ((622604724547755441 : Rat) / 4468947137000000000)
def q11EdgeS005G007082P06AtanReduced : Rat := ((622604724547755441 : Rat) / 4468947137000000000)
def q11EdgeS005G007082P06AtanRatio : Rat := ((-1978528238808978236 : Rat) / 18498393272547755441)
def q11EdgeS005G007082P06AtanDown : Rat := ((-7350012689 : Rat) / 68719476736)
def q11EdgeS005G007082P06AtanUp : Rat := ((-117600203023 : Rat) / 1099511627776)
def q11EdgeS005G007082P06AtanIndex : Nat := 1
theorem q11EdgeS005G007082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082P06AtanArgument = q11EdgeS005G007082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082P06AtanArgument = N3.frac (622604724547755441) (4468947137000000000) := by simp only [q11EdgeS005G007082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4468947137000000000 ≤ (622604724547755441 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P06AtanMagnitude = N3.frac (622604724547755441) (4468947137000000000) := by simp only [q11EdgeS005G007082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (622604724547755441 : Int) * 4468947137000000000 = (622604724547755441 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P06AtanArgument = q11EdgeS005G007082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082P06AtanMagnitude = q11EdgeS005G007082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G007082P06AtanMagnitude = N3.frac (622604724547755441) (4468947137000000000) := by simp only [q11EdgeS005G007082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (622604724547755441 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P06AtanReduced = N3.frac (622604724547755441) (4468947137000000000) := by simp only [q11EdgeS005G007082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (622604724547755441 : Int) * 4468947137000000000 = (622604724547755441 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P06AtanMagnitude = q11EdgeS005G007082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P06AtanIndex_exact : atIdx q11EdgeS005G007082P06AtanReduced = q11EdgeS005G007082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G007082P06AtanReduced = N3.frac (622604724547755441) (4468947137000000000) := by simp only [q11EdgeS005G007082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 4468947137000000000 ≤ (622604724547755441 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (622604724547755441 : Int) * 8 < (3 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G007082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G007082P06AtanIndex]
theorem q11EdgeS005G007082P06AtanRatio_exact : (q11EdgeS005G007082P06AtanReduced - (q11EdgeS005G007082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082P06AtanReduced * ((q11EdgeS005G007082P06AtanIndex : Rat) / 4)) = q11EdgeS005G007082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G007082P06AtanReduced = N3.frac (622604724547755441) (4468947137000000000) := by simp only [q11EdgeS005G007082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G007082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G007082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((622604724547755441 : Int) * 4 - (1 : Int) * 4468947137000000000) * (4468947137000000000 : Int) = (-494632059702244559 : Int) * 4468947137000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082P06AtanReduced - ((q11EdgeS005G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-494632059702244559) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (622604724547755441 : Int) * (1 : Int) * (17875788548000000000 : Int) = (622604724547755441 : Int) * 4468947137000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P06AtanReduced * ((q11EdgeS005G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (622604724547755441) (17875788548000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 17875788548000000000 + (622604724547755441 : Int) * 1) * (17875788548000000000 : Int) = (18498393272547755441 : Int) * 1 * 17875788548000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082P06AtanReduced * ((q11EdgeS005G007082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18498393272547755441) (17875788548000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18498393272547755441 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18498393272547755441 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-494632059702244559 : Int) * 17875788548000000000 * (18498393272547755441 : Int) = (-1978528238808978236 : Int) * 4468947137000000000 * (18498393272547755441 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082P06AtanReduced - ((q11EdgeS005G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P06AtanReduced * ((q11EdgeS005G007082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1978528238808978236) (18498393272547755441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082P06AtanRatio = N3.frac (-1978528238808978236) (18498393272547755441) := by simp only [q11EdgeS005G007082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (18498393272547755441 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (18498393272547755441 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1978528238808978236 : Int) * 18498393272547755441 = (-1978528238808978236 : Int) * 18498393272547755441 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082P06AtanReduced - ((q11EdgeS005G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P06AtanReduced * ((q11EdgeS005G007082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082P06AtanDown_exact : rdn q11EdgeS005G007082P06AtanRatio = q11EdgeS005G007082P06AtanDown := by
  have hBridge1 : q11EdgeS005G007082P06AtanRatio = N3.frac (-1978528238808978236) (18498393272547755441) := by simp only [q11EdgeS005G007082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18498393272547755441 : Nat) := by decide +kernel
  have hInt3 : (-117600203024 : Int) * 18498393272547755441 ≤ (-1978528238808978236 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1978528238808978236 : Int) * 1099511627776 < ((-117600203024 : Int)+1) * 18498393272547755441 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082P06AtanRatio) = N3.frac (-117600203024) 1099511627776 := root129_rdn_cert (-117600203024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-117600203024 : Int) * 68719476736 = (-7350012689 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082P06AtanRatio) = q11EdgeS005G007082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082P06AtanUp_exact : rup q11EdgeS005G007082P06AtanRatio = q11EdgeS005G007082P06AtanUp := by
  have hBridge1 : q11EdgeS005G007082P06AtanRatio = N3.frac (-1978528238808978236) (18498393272547755441) := by simp only [q11EdgeS005G007082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18498393272547755441 : Nat) := by decide +kernel
  have hInt3 : ((-117600203023 : Int)-1) * 18498393272547755441 < (-1978528238808978236 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1978528238808978236 : Int) * 1099511627776 ≤ (-117600203023 : Int) * 18498393272547755441 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082P06AtanRatio) = N3.frac (-117600203023) 1099511627776 := root129_rup_cert (-117600203023 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P06AtanUp = N3.frac (-117600203023) (1099511627776) := by simp only [q11EdgeS005G007082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-117600203023 : Int) * 1099511627776 = (-117600203023 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082P06AtanRatio) = q11EdgeS005G007082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082P06AtanH0 : Rat := ((8106880235317617825983141573001813942835808682354471740409057734903572241968020253054725198062003629871106023653 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS005G007082P06AtanH1 : Rat := ((570497618208553360739845710178103189512178294145112727816265423590138282277344196594588347 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS005G007082P06AtanH2 : Rat := ((72390325177366163170191320177041367475655658998719906500828727524773 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS005G007082P06AtanH3 : Rat := ((2188313787884499600279629531477848173552590335 : Rat) / (693 * 2 ^ 144))
def q11EdgeS005G007082P06AtanH4 : Rat := ((51459827132809948254167 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G007082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P06AtanP1 : Rat := ((54022686528461010721 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G007082P06AtanP2 : Rat := ((2918450659752362770117473064260876939841 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G007082P06AtanP3 : Rat := ((157662545140582117080249335528154368447467243372176373035361 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G007082P06AtanP4 : Rat := ((8517354253409001526078859281472648926062942285440636362108188663388804733105281 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G007082P06AtanP5 : Rat := ((460130358883768556442208332472247946358703428106899549257401348956131021416862198657691446162717601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G007082P06AtanP6 : Rat := ((24857478140206093740483490590620405723813233079379614015533821684819135804168239531011181455956309005202186452556400321 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G007082P06AtanH6_exact : hsum (-q11EdgeS005G007082P06AtanDown ^ 2) 6 0 = q11EdgeS005G007082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge8 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (-54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082P06AtanH5_exact : hsum (-q11EdgeS005G007082P06AtanDown ^ 2) 5 1 = q11EdgeS005G007082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge8 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (-54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-54022686528461010721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH6)) = q11EdgeS005G007082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P06AtanDown ^ 2) 5 0 q11EdgeS005G007082P06AtanH6 q11EdgeS005G007082P06AtanH5 q11EdgeS005G007082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8f47b1c76e64e138 : q11EdgeS005G007082P06AtanH4 = N3.frac (51459827132809948254167) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanH4_exact : hsum (-q11EdgeS005G007082P06AtanDown ^ 2) 4 2 = q11EdgeS005G007082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge8 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (-54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P06AtanH4 = N3.frac (51459827132809948254167) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8f47b1c76e64e138
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-54022686528461010721 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-54022686528461010721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH5) = N3.frac (-54022686528461010721) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-54022686528461010721 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51459827132809948254167 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH5)) = N3.frac (51459827132809948254167) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51459827132809948254167 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51459827132809948254167 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH5)) = q11EdgeS005G007082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P06AtanDown ^ 2) 4 1 q11EdgeS005G007082P06AtanH5 q11EdgeS005G007082P06AtanH4 q11EdgeS005G007082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8b641e55ceffde1a : q11EdgeS005G007082P06AtanH3 = N3.frac (2188313787884499600279629531477848173552590335) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanH3_exact : hsum (-q11EdgeS005G007082P06AtanDown ^ 2) 3 3 = q11EdgeS005G007082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge8 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (-54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P06AtanH3 = N3.frac (2188313787884499600279629531477848173552590335) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_8b641e55ceffde1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P06AtanH4 = N3.frac (51459827132809948254167) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8f47b1c76e64e138
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-54022686528461010721 : Int) * (51459827132809948254167 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2779998110004584390343796787762802219924407 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH4) = N3.frac (-2779998110004584390343796787762802219924407) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2779998110004584390343796787762802219924407 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2188313787884499600279629531477848173552590335 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH4)) = N3.frac (2188313787884499600279629531477848173552590335) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2188313787884499600279629531477848173552590335 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2188313787884499600279629531477848173552590335 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH4)) = q11EdgeS005G007082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P06AtanDown ^ 2) 3 2 q11EdgeS005G007082P06AtanH4 q11EdgeS005G007082P06AtanH3 q11EdgeS005G007082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b2945c7683e591cd : q11EdgeS005G007082P06AtanH2 = N3.frac (72390325177366163170191320177041367475655658998719906500828727524773) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanH2_exact : hsum (-q11EdgeS005G007082P06AtanDown ^ 2) 2 4 = q11EdgeS005G007082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge8 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (-54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P06AtanH2 = N3.frac (72390325177366163170191320177041367475655658998719906500828727524773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b2945c7683e591cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P06AtanH3 = N3.frac (2188313787884499600279629531477848173552590335) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_8b641e55ceffde1a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-54022686528461010721 : Int) * (2188313787884499600279629531477848173552590335 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-118218589788793442293174601548448424267728422772125519681755981535 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH3) = N3.frac (-118218589788793442293174601548448424267728422772125519681755981535) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-118218589788793442293174601548448424267728422772125519681755981535 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72390325177366163170191320177041367475655658998719906500828727524773 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH3)) = N3.frac (72390325177366163170191320177041367475655658998719906500828727524773) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72390325177366163170191320177041367475655658998719906500828727524773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72390325177366163170191320177041367475655658998719906500828727524773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH3)) = q11EdgeS005G007082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P06AtanDown ^ 2) 2 3 q11EdgeS005G007082P06AtanH3 q11EdgeS005G007082P06AtanH2 q11EdgeS005G007082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fcdca19f443b158c : q11EdgeS005G007082P06AtanH1 = N3.frac (570497618208553360739845710178103189512178294145112727816265423590138282277344196594588347) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanH1_exact : hsum (-q11EdgeS005G007082P06AtanDown ^ 2) 1 5 = q11EdgeS005G007082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge8 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (-54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P06AtanH1 = N3.frac (570497618208553360739845710178103189512178294145112727816265423590138282277344196594588347) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fcdca19f443b158c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P06AtanH2 = N3.frac (72390325177366163170191320177041367475655658998719906500828727524773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b2945c7683e591cd
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-54022686528461010721 : Int) * (72390325177366163170191320177041367475655658998719906500828727524773 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3910719844750210949620786431474880803848560025823885827470469721460936772131852146091333 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH2) = N3.frac (-3910719844750210949620786431474880803848560025823885827470469721460936772131852146091333) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3910719844750210949620786431474880803848560025823885827470469721460936772131852146091333 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (570497618208553360739845710178103189512178294145112727816265423590138282277344196594588347 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH2)) = N3.frac (570497618208553360739845710178103189512178294145112727816265423590138282277344196594588347) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (570497618208553360739845710178103189512178294145112727816265423590138282277344196594588347 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (570497618208553360739845710178103189512178294145112727816265423590138282277344196594588347 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH2)) = q11EdgeS005G007082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P06AtanDown ^ 2) 1 4 q11EdgeS005G007082P06AtanH2 q11EdgeS005G007082P06AtanH1 q11EdgeS005G007082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_19a7b7d0ee72806a : q11EdgeS005G007082P06AtanH0 = N3.frac (8106880235317617825983141573001813942835808682354471740409057734903572241968020253054725198062003629871106023653) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanH0_exact : hsum (-q11EdgeS005G007082P06AtanDown ^ 2) 0 6 = q11EdgeS005G007082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge8 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (-54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P06AtanH0 = N3.frac (8106880235317617825983141573001813942835808682354471740409057734903572241968020253054725198062003629871106023653) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_19a7b7d0ee72806a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P06AtanH1 = N3.frac (570497618208553360739845710178103189512178294145112727816265423590138282277344196594588347) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fcdca19f443b158c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-54022686528461010721 : Int) * (570497618208553360739845710178103189512178294145112727816265423590138282277344196594588347 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-30819813993714308653908694873238857020931349612856611591705481455532030054098003546991831341219926134548668187 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH1) = N3.frac (-30819813993714308653908694873238857020931349612856611591705481455532030054098003546991831341219926134548668187) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-30819813993714308653908694873238857020931349612856611591705481455532030054098003546991831341219926134548668187 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8106880235317617825983141573001813942835808682354471740409057734903572241968020253054725198062003629871106023653 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH1)) = N3.frac (8106880235317617825983141573001813942835808682354471740409057734903572241968020253054725198062003629871106023653) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8106880235317617825983141573001813942835808682354471740409057734903572241968020253054725198062003629871106023653 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8106880235317617825983141573001813942835808682354471740409057734903572241968020253054725198062003629871106023653 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P06AtanDown ^ 2)) * q11EdgeS005G007082P06AtanH1)) = q11EdgeS005G007082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P06AtanDown ^ 2) 0 5 q11EdgeS005G007082P06AtanH1 q11EdgeS005G007082P06AtanH0 q11EdgeS005G007082P06AtanH1_exact hBridge33
theorem q11EdgeS005G007082P06AtanP0_exact : (q11EdgeS005G007082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G007082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dabc557320516d89 : q11EdgeS005G007082P06AtanP1 = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanP1_exact : (q11EdgeS005G007082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G007082P06AtanP1 = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dabc557320516d89
  have hBridge2 : q11EdgeS005G007082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge10 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (54022686528461010721 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P06AtanP0 * (q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54022686528461010721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (54022686528461010721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P06AtanP0 * (q11EdgeS005G007082P06AtanDown ^ 2)) = q11EdgeS005G007082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06AtanDown ^ 2) 0 q11EdgeS005G007082P06AtanP0 q11EdgeS005G007082P06AtanP1 q11EdgeS005G007082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a6c63acb27edd8a8 : q11EdgeS005G007082P06AtanP2 = N3.frac (2918450659752362770117473064260876939841) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanP2_exact : (q11EdgeS005G007082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G007082P06AtanP2 = N3.frac (2918450659752362770117473064260876939841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a6c63acb27edd8a8
  have hBridge2 : q11EdgeS005G007082P06AtanP1 = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dabc557320516d89
  have hBridge3 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge10 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54022686528461010721 : Int) * (54022686528461010721 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2918450659752362770117473064260876939841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P06AtanP1 * (q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (2918450659752362770117473064260876939841) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2918450659752362770117473064260876939841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2918450659752362770117473064260876939841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P06AtanP1 * (q11EdgeS005G007082P06AtanDown ^ 2)) = q11EdgeS005G007082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06AtanDown ^ 2) 1 q11EdgeS005G007082P06AtanP1 q11EdgeS005G007082P06AtanP2 q11EdgeS005G007082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7d00a6ef1b050463 : q11EdgeS005G007082P06AtanP3 = N3.frac (157662545140582117080249335528154368447467243372176373035361) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanP3_exact : (q11EdgeS005G007082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G007082P06AtanP3 = N3.frac (157662545140582117080249335528154368447467243372176373035361) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7d00a6ef1b050463
  have hBridge2 : q11EdgeS005G007082P06AtanP2 = N3.frac (2918450659752362770117473064260876939841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a6c63acb27edd8a8
  have hBridge3 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge10 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2918450659752362770117473064260876939841 : Int) * (54022686528461010721 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (157662545140582117080249335528154368447467243372176373035361 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P06AtanP2 * (q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (157662545140582117080249335528154368447467243372176373035361) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157662545140582117080249335528154368447467243372176373035361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (157662545140582117080249335528154368447467243372176373035361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P06AtanP2 * (q11EdgeS005G007082P06AtanDown ^ 2)) = q11EdgeS005G007082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06AtanDown ^ 2) 2 q11EdgeS005G007082P06AtanP2 q11EdgeS005G007082P06AtanP3 q11EdgeS005G007082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fd11e22acb5b5b08 : q11EdgeS005G007082P06AtanP4 = N3.frac (8517354253409001526078859281472648926062942285440636362108188663388804733105281) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanP4_exact : (q11EdgeS005G007082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G007082P06AtanP4 = N3.frac (8517354253409001526078859281472648926062942285440636362108188663388804733105281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fd11e22acb5b5b08
  have hBridge2 : q11EdgeS005G007082P06AtanP3 = N3.frac (157662545140582117080249335528154368447467243372176373035361) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7d00a6ef1b050463
  have hBridge3 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge10 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157662545140582117080249335528154368447467243372176373035361 : Int) * (54022686528461010721 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (8517354253409001526078859281472648926062942285440636362108188663388804733105281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P06AtanP3 * (q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (8517354253409001526078859281472648926062942285440636362108188663388804733105281) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8517354253409001526078859281472648926062942285440636362108188663388804733105281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (8517354253409001526078859281472648926062942285440636362108188663388804733105281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P06AtanP3 * (q11EdgeS005G007082P06AtanDown ^ 2)) = q11EdgeS005G007082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06AtanDown ^ 2) 3 q11EdgeS005G007082P06AtanP3 q11EdgeS005G007082P06AtanP4 q11EdgeS005G007082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fa3235ed6eb46c87 : q11EdgeS005G007082P06AtanP5 = N3.frac (460130358883768556442208332472247946358703428106899549257401348956131021416862198657691446162717601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanP5_exact : (q11EdgeS005G007082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G007082P06AtanP5 = N3.frac (460130358883768556442208332472247946358703428106899549257401348956131021416862198657691446162717601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fa3235ed6eb46c87
  have hBridge2 : q11EdgeS005G007082P06AtanP4 = N3.frac (8517354253409001526078859281472648926062942285440636362108188663388804733105281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fd11e22acb5b5b08
  have hBridge3 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge10 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8517354253409001526078859281472648926062942285440636362108188663388804733105281 : Int) * (54022686528461010721 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (460130358883768556442208332472247946358703428106899549257401348956131021416862198657691446162717601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P06AtanP4 * (q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (460130358883768556442208332472247946358703428106899549257401348956131021416862198657691446162717601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (460130358883768556442208332472247946358703428106899549257401348956131021416862198657691446162717601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (460130358883768556442208332472247946358703428106899549257401348956131021416862198657691446162717601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P06AtanP4 * (q11EdgeS005G007082P06AtanDown ^ 2)) = q11EdgeS005G007082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06AtanDown ^ 2) 4 q11EdgeS005G007082P06AtanP4 q11EdgeS005G007082P06AtanP5 q11EdgeS005G007082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f42a2029c66753a2 : q11EdgeS005G007082P06AtanP6 = N3.frac (24857478140206093740483490590620405723813233079379614015533821684819135804168239531011181455956309005202186452556400321) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanP6_exact : (q11EdgeS005G007082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G007082P06AtanP6 = N3.frac (24857478140206093740483490590620405723813233079379614015533821684819135804168239531011181455956309005202186452556400321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_f42a2029c66753a2
  have hBridge2 : q11EdgeS005G007082P06AtanP5 = N3.frac (460130358883768556442208332472247946358703428106899549257401348956131021416862198657691446162717601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fa3235ed6eb46c87
  have hBridge3 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7350012689 : Int) * (-7350012689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (54022686528461010721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P06AtanDown ^ 2) = (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanDown) := pow_two q11EdgeS005G007082P06AtanDown
  have hBridge10 : (q11EdgeS005G007082P06AtanDown ^ 2) = N3.frac (54022686528461010721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (460130358883768556442208332472247946358703428106899549257401348956131021416862198657691446162717601 : Int) * (54022686528461010721 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (24857478140206093740483490590620405723813233079379614015533821684819135804168239531011181455956309005202186452556400321 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P06AtanP5 * (q11EdgeS005G007082P06AtanDown ^ 2)) = N3.frac (24857478140206093740483490590620405723813233079379614015533821684819135804168239531011181455956309005202186452556400321) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24857478140206093740483490590620405723813233079379614015533821684819135804168239531011181455956309005202186452556400321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (24857478140206093740483490590620405723813233079379614015533821684819135804168239531011181455956309005202186452556400321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P06AtanP5 * (q11EdgeS005G007082P06AtanDown ^ 2)) = q11EdgeS005G007082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P06AtanDown ^ 2) 5 q11EdgeS005G007082P06AtanP5 q11EdgeS005G007082P06AtanP6 q11EdgeS005G007082P06AtanP5_exact hBridge19
def q11EdgeS005G007082P06AtanSeries : QI := ⟨((-3658009980756118676510838458039878452176733579511790754453153015388371432384332090567933908485657583483711889724625402564505579531515680604336601 : Rat) / (45045 * 2 ^ 468)), ((-3658009980723628819654273341175682032942718298597352353874362186859906545087965544198071397035267667205545676565658517400629217827043375614479911 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS005G007082P06AtanShifted : QI := ⟨((453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119 : Rat) / (4295825958251953125 * 2 ^ 468)), ((453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS005G007082P06AtanPositive : QI := ⟨((453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119 : Rat) / (4295825958251953125 * 2 ^ 468)), ((453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS005G007082P06AtanValue : QI := ⟨((76101035741 : Rat) / 549755813888), ((38050517871 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9ad2c01d9f096711 : q11EdgeS005G007082P06AtanSeries.lo = N3.frac (-3658009980756118676510838458039878452176733579511790754453153015388371432384332090567933908485657583483711889724625402564505579531515680604336601) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9517b75d9aa6c17a : q11EdgeS005G007082P06AtanSeries.hi = N3.frac (-3658009980723628819654273341175682032942718298597352353874362186859906545087965544198071397035267667205545676565658517400629217827043375614479911) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanSeries_exact : atser q11EdgeS005G007082P06AtanRatio = q11EdgeS005G007082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082P06AtanRatio q11EdgeS005G007082P06AtanDown q11EdgeS005G007082P06AtanUp q11EdgeS005G007082P06AtanH0 q11EdgeS005G007082P06AtanP6 q11EdgeS005G007082P06AtanSeries
    q11EdgeS005G007082P06AtanDown_exact q11EdgeS005G007082P06AtanUp_exact q11EdgeS005G007082P06AtanH0_exact q11EdgeS005G007082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P06AtanDown = N3.frac (-7350012689) (68719476736) := by simp only [q11EdgeS005G007082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P06AtanUp = N3.frac (-117600203023) (1099511627776) := by simp only [q11EdgeS005G007082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P06AtanH0 = N3.frac (8106880235317617825983141573001813942835808682354471740409057734903572241968020253054725198062003629871106023653) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_19a7b7d0ee72806a
  have hBridge7 : q11EdgeS005G007082P06AtanP6 = N3.frac (24857478140206093740483490590620405723813233079379614015533821684819135804168239531011181455956309005202186452556400321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_f42a2029c66753a2
  have hInt8 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-7350012689 : Int) * 1 < (0 : Int) * 68719476736 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7350012689 : Int) * (8106880235317617825983141573001813942835808682354471740409057734903572241968020253054725198062003629871106023653 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-59585672597787796966228684461646752299860314458881737687898488402074854169893127192161221217163764888316688708313884132917 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanH0) = N3.frac (-59585672597787796966228684461646752299860314458881737687898488402074854169893127192161221217163764888316688708313884132917) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G007082P06AtanDown) = N3.frac (7350012689) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7350012689) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7350012689 : Int) * (24857478140206093740483490590620405723813233079379614015533821684819135804168239531011181455956309005202186452556400321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (182702779747054910067677128836072086452355492599554707262095832492084006830650779643723592702160365817841037436833438847513673169 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G007082P06AtanDown) * q11EdgeS005G007082P06AtanP6) = N3.frac (182702779747054910067677128836072086452355492599554707262095832492084006830650779643723592702160365817841037436833438847513673169) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (182702779747054910067677128836072086452355492599554707262095832492084006830650779643723592702160365817841037436833438847513673169 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (182702779747054910067677128836072086452355492599554707262095832492084006830650779643723592702160365817841037436833438847513673169 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G007082P06AtanDown) * q11EdgeS005G007082P06AtanP6) / (13 : Rat)) = N3.frac (182702779747054910067677128836072086452355492599554707262095832492084006830650779643723592702160365817841037436833438847513673169) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-59585672597787796966228684461646752299860314458881737687898488402074854169893127192161221217163764888316688708313884132917 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (182702779747054910067677128836072086452355492599554707262095832492084006830650779643723592702160365817841037436833438847513673169 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3658009980756118676510838458039878452176733579511790754453153015388371432384332090567933908485657583483711889724625402564505579531515680604336601 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanH0) - (((-q11EdgeS005G007082P06AtanDown) * q11EdgeS005G007082P06AtanP6) / (13 : Rat))) = N3.frac (-3658009980756118676510838458039878452176733579511790754453153015388371432384332090567933908485657583483711889724625402564505579531515680604336601) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-59585672597787796966228684461646752299860314458881737687898488402074854169893127192161221217163764888316688708313884132917 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (182702779747054910067677128836072086452355492599554707262095832492084006830650779643723592702160365817841037436833438847513673169 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3658009980754852546247191367513109449673899599952675930889438101267045108265161948400597498582726578986285918389507764175068323800302410849275431 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanH0) + (((-q11EdgeS005G007082P06AtanDown) * q11EdgeS005G007082P06AtanP6) / (13 : Rat))) = N3.frac (-3658009980754852546247191367513109449673899599952675930889438101267045108265161948400597498582726578986285918389507764175068323800302410849275431) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-117600203023 : Int) * 68719476736 - (-7350012689 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge44 : (q11EdgeS005G007082P06AtanUp - q11EdgeS005G007082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3658009980754852546247191367513109449673899599952675930889438101267045108265161948400597498582726578986285918389507764175068323800302410849275431 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3658009980723628819654273341175682032942718298597352353874362186859906545087965544198071397035267667205545676565658517400629217827043375614479911 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanH0) + (((-q11EdgeS005G007082P06AtanDown) * q11EdgeS005G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P06AtanUp - q11EdgeS005G007082P06AtanDown)) = N3.frac (-3658009980723628819654273341175682032942718298597352353874362186859906545087965544198071397035267667205545676565658517400629217827043375614479911) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G007082P06AtanSeries.lo = N3.frac (-3658009980756118676510838458039878452176733579511790754453153015388371432384332090567933908485657583483711889724625402564505579531515680604336601) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9ad2c01d9f096711
  have hBridge53 : q11EdgeS005G007082P06AtanSeries.hi = N3.frac (-3658009980723628819654273341175682032942718298597352353874362186859906545087965544198071397035267667205545676565658517400629217827043375614479911) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9517b75d9aa6c17a
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3658009980756118676510838458039878452176733579511790754453153015388371432384332090567933908485657583483711889724625402564505579531515680604336601 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3658009980756118676510838458039878452176733579511790754453153015388371432384332090567933908485657583483711889724625402564505579531515680604336601 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanH0) - (((-q11EdgeS005G007082P06AtanDown) * q11EdgeS005G007082P06AtanP6) / (13 : Rat))) = q11EdgeS005G007082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3658009980723628819654273341175682032942718298597352353874362186859906545087965544198071397035267667205545676565658517400629217827043375614479911 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3658009980723628819654273341175682032942718298597352353874362186859906545087965544198071397035267667205545676565658517400629217827043375614479911 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G007082P06AtanDown * q11EdgeS005G007082P06AtanH0) + (((-q11EdgeS005G007082P06AtanDown) * q11EdgeS005G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P06AtanUp - q11EdgeS005G007082P06AtanDown)) = q11EdgeS005G007082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cc71fe972d512dcb : q11EdgeS005G007082P06AtanShifted.lo = N3.frac (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a6c273eeac31e0a : q11EdgeS005G007082P06AtanShifted.hi = N3.frac (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanShifted_exact : atanS q11EdgeS005G007082P06AtanReduced = q11EdgeS005G007082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082P06AtanReduced q11EdgeS005G007082P06AtanRatio q11EdgeS005G007082P06AtanIndex q11EdgeS005G007082P06AtanSeries q11EdgeS005G007082P06AtanShifted
    q11EdgeS005G007082P06AtanIndex_exact q11EdgeS005G007082P06AtanRatio_exact q11EdgeS005G007082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P06AtanSeries.lo = N3.frac (-3658009980756118676510838458039878452176733579511790754453153015388371432384332090567933908485657583483711889724625402564505579531515680604336601) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9ad2c01d9f096711
  have hBridge9 : q11EdgeS005G007082P06AtanSeries.hi = N3.frac (-3658009980723628819654273341175682032942718298597352353874362186859906545087965544198071397035267667205545676565658517400629217827043375614479911) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9517b75d9aa6c17a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3658009980756118676510838458039878452176733579511790754453153015388371432384332090567933908485657583483711889724625402564505579531515680604336601 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G007082P06AtanSeries.lo) = N3.frac (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3658009980723628819654273341175682032942718298597352353874362186859906545087965544198071397035267667205545676565658517400629217827043375614479911 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G007082P06AtanSeries.hi) = N3.frac (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082P06AtanShifted.lo = N3.frac (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cc71fe972d512dcb
  have hBridge21 : q11EdgeS005G007082P06AtanShifted.hi = N3.frac (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7a6c273eeac31e0a
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G007082P06AtanSeries.lo) = q11EdgeS005G007082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G007082P06AtanSeries.hi) = q11EdgeS005G007082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5e4d7cc96d5cdcdf : q11EdgeS005G007082P06AtanPositive.lo = N3.frac (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f74dbeae33bc8b71 : q11EdgeS005G007082P06AtanPositive.hi = N3.frac (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P06AtanPositive_exact : atanP q11EdgeS005G007082P06AtanMagnitude = q11EdgeS005G007082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082P06AtanMagnitude q11EdgeS005G007082P06AtanReduced q11EdgeS005G007082P06AtanShifted q11EdgeS005G007082P06AtanPositive
    q11EdgeS005G007082P06AtanReduced_exact q11EdgeS005G007082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P06AtanMagnitude = N3.frac (622604724547755441) (4468947137000000000) := by simp only [q11EdgeS005G007082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (622604724547755441 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P06AtanShifted.lo = N3.frac (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cc71fe972d512dcb
  have hBridge10 : q11EdgeS005G007082P06AtanShifted.hi = N3.frac (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7a6c273eeac31e0a
  have hBridge11 : q11EdgeS005G007082P06AtanPositive.lo = N3.frac (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5e4d7cc96d5cdcdf
  have hBridge12 : q11EdgeS005G007082P06AtanPositive.hi = N3.frac (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f74dbeae33bc8b71
  have hInt13 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G007082P06AtanShifted.lo = q11EdgeS005G007082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G007082P06AtanShifted.hi = q11EdgeS005G007082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G007082P06AtanValue_exact : atanI q11EdgeS005G007082P06AtanArgument = q11EdgeS005G007082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082P06AtanArgument q11EdgeS005G007082P06AtanMagnitude q11EdgeS005G007082P06AtanPositive q11EdgeS005G007082P06AtanValue
    q11EdgeS005G007082P06AtanMagnitude_exact q11EdgeS005G007082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P06AtanArgument = N3.frac (622604724547755441) (4468947137000000000) := by simp only [q11EdgeS005G007082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4468947137000000000 ≤ (622604724547755441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P06AtanPositive.lo = N3.frac (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5e4d7cc96d5cdcdf
  have hBridge10 : q11EdgeS005G007082P06AtanPositive.hi = N3.frac (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f74dbeae33bc8b71
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (152202071482 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 983471350208942467108251686288429819172064573471616811115211046042628126749236520971128939403150143446993065519221463132015055128598394208802922119939273785344 rfl
  have hInt13 : (453216158565436637234844473105441205998052546637458084685930015104455241107626145975864379644553239897179161823686138648610700395052496208319581491262218080119 : Int) * 1099511627776 < ((152202071482 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2290573683380618771371177406343086605823912935744407391422761556166561546557564424651698648536997837621461713056204535369591557907496323743197077880060726214655 rfl
  have hBridge14 : (rdn q11EdgeS005G007082P06AtanPositive.lo) = N3.frac (152202071482) 1099511627776 := root129_rdn_cert (152202071482 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((152202071484 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1116234738142044795315959190333897331650801720399424680904391835112000358686764198735687765338386122035968131757270940246308189807163781701848211674977531854847 rfl
  have hInt17 : (453216158568535111444174728400910544847884261050065477942682264896796370713908922766153741299591783450084650255235731367861673377693947359781478684924739547273 : Int) * 1099511627776 ≤ (152202071484 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2157810295447516443163469902297619093345175788816599521633580767097189314620036746887139822601761859032486646818155058255298423228930936250151788325022468145152 rfl
  have hBridge18 : (rup q11EdgeS005G007082P06AtanPositive.hi) = N3.frac (152202071484) 1099511627776 := root129_rup_cert (152202071484 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082P06AtanValue.lo = N3.frac (76101035741) (549755813888) := by simp only [q11EdgeS005G007082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082P06AtanValue.hi = N3.frac (38050517871) (274877906944) := by simp only [q11EdgeS005G007082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (152202071482 : Int) * 549755813888 = (76101035741 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082P06AtanPositive.lo) = q11EdgeS005G007082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (152202071484 : Int) * 274877906944 = (38050517871 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082P06AtanPositive.hi) = q11EdgeS005G007082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082P06 : EV := ⟨⟨((24253007805 : Rat) / 1099511627776), ((24253008091 : Rat) / 1099511627776)⟩, ⟨((318232045239 : Rat) / 2199023255552), ((318232048793 : Rat) / 2199023255552)⟩, ⟨((76101035741 : Rat) / 549755813888), ((38050517871 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G007082P06AtU_exact : edge q11EdgeS005G007082P06U q11EdgeS005G007082Y = q11EdgeS005G007082P06 := by
  refine q11Edge082_exact q11EdgeS005G007082P06U q11EdgeS005G007082Y q11EdgeS005G007082P06LogArgument q11EdgeS005G007082P06AtanArgument q11EdgeS005G007082P06LogValue q11EdgeS005G007082P06AtanValue q11EdgeS005G007082P06
    q11EdgeS005G007082P06LogArgument_exact q11EdgeS005G007082P06AtanArgument_exact q11EdgeS005G007082P06LogValue_exact q11EdgeS005G007082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P06U = N3.frac (622604724547755441) (3904186467964045000) := by simp only [q11EdgeS005G007082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 3904186467964045000 ≤ (622604724547755441 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082P06LogValue.lo = N3.frac (318232045239) (1099511627776) := by simp only [q11EdgeS005G007082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082P06LogValue.hi = N3.frac (318232048793) (1099511627776) := by simp only [q11EdgeS005G007082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (318232045239 : Int) * (2199023255552 : Int) = (318232045239 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.lo) = N3.frac (318232045239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (318232048793 : Int) * (2199023255552 : Int) = (318232048793 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.hi) = N3.frac (318232048793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082P06AtanValue.lo = N3.frac (76101035741) (549755813888) := by simp only [q11EdgeS005G007082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082P06AtanValue.hi = N3.frac (38050517871) (274877906944) := by simp only [q11EdgeS005G007082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((318232045239 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880791210313 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1880791210313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (622604724547755441 : Int) * (-1880791210313 : Int) * (8585396837064358389182627840000 : Int) = (-1170989493428764937445921063033 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1170989493428764937445921063033) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6707341278956529991548928 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (76101035741 : Int) * (6707341278956529991548928 : Int) = (1062785955617114448490625 : Int) * 780837293592809 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082P06AtanValue.lo) = N3.frac (1062785955617114448490625) (6707341278956529991548928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6707341278956529991548928 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1170989493428764937445921063033 : Int) * 6707341278956529991548928 + (1062785955617114448490625 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (189376529761141556622078936967 : Int) * 8585396837064358389182627840000 * 6707341278956529991548928 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P06AtanValue.lo)) = N3.frac (189376529761141556622078936967) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((318232048793 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880791206759 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1880791206759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (622604724547755441 : Int) * (-1880791206759 : Int) * (8585396837064358389182627840000 : Int) = (-1170989491216027746403198225719 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1170989491216027746403198225719) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3353670639478264995774464 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (38050517871 : Int) * (3353670639478264995774464 : Int) = (531392977815539954146875 : Int) * 780837293592809 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082P06AtanValue.hi) = N3.frac (531392977815539954146875) (3353670639478264995774464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3353670639478264995774464 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1170989491216027746403198225719 : Int) * 3353670639478264995774464 + (531392977815539954146875 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (189376531991754536212801774281 : Int) * 8585396837064358389182627840000 * 3353670639478264995774464 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P06AtanValue.hi)) = N3.frac (189376531991754536212801774281) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt79 : (24253007805 : Int) * 8585396837064358389182627840000 ≤ (189376529761141556622078936967 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (189376529761141556622078936967 : Int) * 1099511627776 < ((24253007805 : Int)+1) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P06AtanValue.lo))) = N3.frac (24253007805) 1099511627776 := root129_rdn_cert (24253007805 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt83 : ((24253008091 : Int)-1) * 8585396837064358389182627840000 < (189376531991754536212801774281 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (189376531991754536212801774281 : Int) * 1099511627776 ≤ (24253008091 : Int) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P06AtanValue.hi))) = N3.frac (24253008091) 1099511627776 := root129_rup_cert (24253008091 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082P06.g.lo = N3.frac (24253007805) (1099511627776) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (24253007805 : Int) * 1099511627776 = (24253007805 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P06AtanValue.lo))) = q11EdgeS005G007082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082P06.g.hi = N3.frac (24253008091) (1099511627776) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (24253008091 : Int) * 1099511627776 = (24253008091 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P06AtanValue.hi))) = q11EdgeS005G007082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082P06.l.lo = N3.frac (318232045239) (2199023255552) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (318232045239 : Int) * 2199023255552 = (318232045239 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.lo) = q11EdgeS005G007082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082P06.l.hi = N3.frac (318232048793) (2199023255552) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (318232048793 : Int) * 2199023255552 = (318232048793 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P06LogValue.hi) = q11EdgeS005G007082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082P06.a.lo = N3.frac (76101035741) (549755813888) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (76101035741 : Int) * 549755813888 = (76101035741 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082P06AtanValue.lo = q11EdgeS005G007082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082P06.a.hi = N3.frac (38050517871) (274877906944) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (38050517871 : Int) * 274877906944 = (38050517871 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082P06AtanValue.hi = q11EdgeS005G007082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082P06_exact : edge (q11EdgeS005G007082X - pinnedEdge 6) q11EdgeS005G007082Y = q11EdgeS005G007082P06 := by
  rw [q11EdgeS005G007082P06U_exact]
  exact q11EdgeS005G007082P06AtU_exact

end Li2Lean.P0.Q11Data
end
