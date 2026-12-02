/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G001.Coordinates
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

def q11EdgeS005G001082P07U : Rat := ((384491308170525666827 : Rat) / 951524225085848755625)
def q11EdgeS005G001082P07LogArgument : Rat := ((1218037121541619299509013944978793008247929 : Rat) / 905398350925224966333955040092360969140625)
def q11EdgeS005G001082P07AtanArgument : Rat := ((384491308170525666827 : Rat) / 1034506430856250000000)
theorem q11EdgeS005G001082P07U_exact : q11EdgeS005G001082X - pinnedEdge 7 = q11EdgeS005G001082P07U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (951524225085848755625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 32 - (36 : Int) * 7612193800686790045000) * (951524225085848755625 : Int) = (384491308170525666827 : Int) * 7612193800686790045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X - pinnedEdge 7) = N3.frac (384491308170525666827) (951524225085848755625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082P07U = N3.frac (384491308170525666827) (951524225085848755625) := by simp only [q11EdgeS005G001082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (951524225085848755625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (951524225085848755625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (384491308170525666827 : Int) * 951524225085848755625 = (384491308170525666827 : Int) * 951524225085848755625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X - pinnedEdge 7) = q11EdgeS005G001082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082P07LogArgument_exact : q11EdgeS005G001082P07U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082P07LogArgument := by
  have hBridge1 : q11EdgeS005G001082P07U = N3.frac (384491308170525666827) (951524225085848755625) := by simp only [q11EdgeS005G001082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (951524225085848755625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (951524225085848755625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (905398350925224966333955040092360969140625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (384491308170525666827 : Int) * (384491308170525666827 : Int) * (905398350925224966333955040092360969140625 : Int) = (147833566058682137400849882478793008247929 : Int) * 951524225085848755625 * 951524225085848755625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P07U * q11EdgeS005G001082P07U) = N3.frac (147833566058682137400849882478793008247929) (905398350925224966333955040092360969140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07U ^ 2) = (q11EdgeS005G001082P07U * q11EdgeS005G001082P07U) := pow_two q11EdgeS005G001082P07U
  have hBridge8 : (q11EdgeS005G001082P07U ^ 2) = N3.frac (147833566058682137400849882478793008247929) (905398350925224966333955040092360969140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2317819778368575913814924902636444081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1655210289370000000 : Int) * (1655210289370000000 : Int) * (2317819778368575913814924902636444081 : Int) = (2739721102036319134996900000000000000 : Int) * 1522438760137358009 * 1522438760137358009 := by decide +kernel
  have hBridge14 : (q11EdgeS005G001082Y * q11EdgeS005G001082Y) = N3.frac (2739721102036319134996900000000000000) (2317819778368575913814924902636444081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G001082Y ^ 2) = (q11EdgeS005G001082Y * q11EdgeS005G001082Y) := pow_two q11EdgeS005G001082Y
  have hBridge16 : (q11EdgeS005G001082Y ^ 2) = N3.frac (2739721102036319134996900000000000000) (2317819778368575913814924902636444081) := hBridge15.trans hBridge14
  have hInt17 : (905398350925224966333955040092360969140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2317819778368575913814924902636444081 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (905398350925224966333955040092360969140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((147833566058682137400849882478793008247929 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 905398350925224966333955040092360969140625) * (905398350925224966333955040092360969140625 : Int) = (1218037121541619299509013944978793008247929 : Int) * 905398350925224966333955040092360969140625 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082P07U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (1218037121541619299509013944978793008247929) (905398350925224966333955040092360969140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082P07LogArgument = N3.frac (1218037121541619299509013944978793008247929) (905398350925224966333955040092360969140625) := by simp only [q11EdgeS005G001082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (905398350925224966333955040092360969140625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (905398350925224966333955040092360969140625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1218037121541619299509013944978793008247929 : Int) * 905398350925224966333955040092360969140625 = (1218037121541619299509013944978793008247929 : Int) * 905398350925224966333955040092360969140625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082P07U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082P07AtanArgument_exact : q11EdgeS005G001082P07U / q11EdgeS005G001082Y = q11EdgeS005G001082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G001082P07U = N3.frac (384491308170525666827) (951524225085848755625) := by simp only [q11EdgeS005G001082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (951524225085848755625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1034506430856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (384491308170525666827 : Int) * 1522438760137358009 * (1034506430856250000000 : Int) = (384491308170525666827 : Int) * 951524225085848755625 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P07U / q11EdgeS005G001082Y) = N3.frac (384491308170525666827) (1034506430856250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082P07AtanArgument = N3.frac (384491308170525666827) (1034506430856250000000) := by simp only [q11EdgeS005G001082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1034506430856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1034506430856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (384491308170525666827 : Int) * 1034506430856250000000 = (384491308170525666827 : Int) * 1034506430856250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P07U / q11EdgeS005G001082Y) = q11EdgeS005G001082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082P07LogK : Int := 1
def q11EdgeS005G001082P07LogDown : Rat := ((369794681211 : Rat) / 549755813888)
def q11EdgeS005G001082P07LogUp : Rat := ((739589362423 : Rat) / 1099511627776)
def q11EdgeS005G001082P07LogY : Rat := ((-179961132677 : Rat) / 919550495099)
theorem q11EdgeS005G001082P07LogK_exact : logRed q11EdgeS005G001082P07LogArgument = q11EdgeS005G001082P07LogK := by
  have hBridge1 : q11EdgeS005G001082P07LogArgument = N3.frac (1218037121541619299509013944978793008247929) (905398350925224966333955040092360969140625) := by simp only [q11EdgeS005G001082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (905398350925224966333955040092360969140625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (126050464406177225849112522688068470353294 : Int) * 1218037121541619299509013944978793008247929 + (-169576346894588638445054099902844281968589 : Int) * 905398350925224966333955040092360969140625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082P07LogArgument.num = (1218037121541619299509013944978793008247929 : Int) ∧ q11EdgeS005G001082P07LogArgument.den = (905398350925224966333955040092360969140625 : Nat) := N3.canonical hInt2 (126050464406177225849112522688068470353294) (-169576346894588638445054099902844281968589) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1218037121541619299509013944978793008247929 := by decide +kernel
  have hInt6 : (1218037121541619299509013944978793008247929 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1218037121541619299509013944978793008247929 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 139 ≤ 905398350925224966333955040092360969140625 := by decide +kernel
  have hInt9 : (905398350925224966333955040092360969140625 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 905398350925224966333955040092360969140625 = 139 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (905398350925224966333955040092360969140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (905398350925224966333955040092360969140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1218037121541619299509013944978793008247929 : Int) * 1 * (905398350925224966333955040092360969140625 : Int) = (1218037121541619299509013944978793008247929 : Int) * 905398350925224966333955040092360969140625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P07LogArgument / pow2z (0 : Int)) = N3.frac (1218037121541619299509013944978793008247929) (905398350925224966333955040092360969140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (905398350925224966333955040092360969140625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 905398350925224966333955040092360969140625 < (1218037121541619299509013944978793008247929 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G001082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 139 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1218037121541619299509013944978793008247929 : Int) - (Nat.log2 905398350925224966333955040092360969140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G001082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G001082P07LogDown_exact : rdn (q11EdgeS005G001082P07LogArgument / pow2z q11EdgeS005G001082P07LogK) = q11EdgeS005G001082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P07LogArgument = N3.frac (1218037121541619299509013944978793008247929) (905398350925224966333955040092360969140625) := by simp only [q11EdgeS005G001082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (905398350925224966333955040092360969140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1810796701850449932667910080184721938281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1218037121541619299509013944978793008247929 : Int) * 1 * (1810796701850449932667910080184721938281250 : Int) = (1218037121541619299509013944978793008247929 : Int) * 905398350925224966333955040092360969140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P07LogArgument / pow2z q11EdgeS005G001082P07LogK) = N3.frac (1218037121541619299509013944978793008247929) (1810796701850449932667910080184721938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1810796701850449932667910080184721938281250 : Nat) := by decide +kernel
  have hInt17 : (739589362422 : Int) * 1810796701850449932667910080184721938281250 ≤ (1218037121541619299509013944978793008247929 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1218037121541619299509013944978793008247929 : Int) * 1099511627776 < ((739589362422 : Int)+1) * 1810796701850449932667910080184721938281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082P07LogArgument / pow2z q11EdgeS005G001082P07LogK)) = N3.frac (739589362422) 1099511627776 := root129_rdn_cert (739589362422 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P07LogDown = N3.frac (369794681211) (549755813888) := by simp only [q11EdgeS005G001082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (739589362422 : Int) * 549755813888 = (369794681211 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082P07LogArgument / pow2z q11EdgeS005G001082P07LogK)) = q11EdgeS005G001082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P07LogUp_exact : rup (q11EdgeS005G001082P07LogArgument / pow2z q11EdgeS005G001082P07LogK) = q11EdgeS005G001082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P07LogArgument = N3.frac (1218037121541619299509013944978793008247929) (905398350925224966333955040092360969140625) := by simp only [q11EdgeS005G001082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (905398350925224966333955040092360969140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1810796701850449932667910080184721938281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1218037121541619299509013944978793008247929 : Int) * 1 * (1810796701850449932667910080184721938281250 : Int) = (1218037121541619299509013944978793008247929 : Int) * 905398350925224966333955040092360969140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P07LogArgument / pow2z q11EdgeS005G001082P07LogK) = N3.frac (1218037121541619299509013944978793008247929) (1810796701850449932667910080184721938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1810796701850449932667910080184721938281250 : Nat) := by decide +kernel
  have hInt17 : ((739589362423 : Int)-1) * 1810796701850449932667910080184721938281250 < (1218037121541619299509013944978793008247929 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1218037121541619299509013944978793008247929 : Int) * 1099511627776 ≤ (739589362423 : Int) * 1810796701850449932667910080184721938281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082P07LogArgument / pow2z q11EdgeS005G001082P07LogK)) = N3.frac (739589362423) 1099511627776 := root129_rup_cert (739589362423 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P07LogUp = N3.frac (739589362423) (1099511627776) := by simp only [q11EdgeS005G001082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (739589362423 : Int) * 1099511627776 = (739589362423 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082P07LogArgument / pow2z q11EdgeS005G001082P07LogK)) = q11EdgeS005G001082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P07LogY_exact : logCoordinate q11EdgeS005G001082P07LogDown = q11EdgeS005G001082P07LogY := by
  have hBridge1 : q11EdgeS005G001082P07LogDown = N3.frac (369794681211) (549755813888) := by simp only [q11EdgeS005G001082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((369794681211 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-179961132677 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082P07LogDown - (1 : Rat)) = N3.frac (-179961132677) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((369794681211 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (919550495099 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P07LogDown + (1 : Rat)) = N3.frac (919550495099) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-179961132677 : Int) * 549755813888 * (919550495099 : Int) = (-179961132677 : Int) * 549755813888 * (919550495099 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082P07LogDown - (1 : Rat)) / (q11EdgeS005G001082P07LogDown + (1 : Rat))) = N3.frac (-179961132677) (919550495099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082P07LogDown = ((q11EdgeS005G001082P07LogDown - (1 : Rat)) / (q11EdgeS005G001082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082P07LogDown = N3.frac (-179961132677) (919550495099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-179961132677 : Int) * 919550495099 = (-179961132677 : Int) * 919550495099 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082P07LogDown = q11EdgeS005G001082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082P07LogH0 : Rat := ((1517392373489203889622011030022273476780022110973517887908150300780407284248381553827561899997572506837296047282761475534348 : Rat) / 1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465)
def q11EdgeS005G001082P07LogH1 : Rat := ((604406284810605038579820700799152960965577393978693618866675137400310957202064165748047552505585027 : Rat) / 1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465)
def q11EdgeS005G001082P07LogH2 : Rat := ((430787939070919142097958930599554709202456012486112572185525584251012137568 : Rat) / 2094868344973681210547841817531071700260711308269766493344857581488826624465)
def q11EdgeS005G001082P07LogH3 : Rat := ((72959097714615620960424242081284773242894992684415 : Rat) / 495490765417105028839621355752610218380263989163493)
def q11EdgeS005G001082P07LogH4 : Rat := ((9592778326874475427894772 : Rat) / 83711738190644786278960299)
def q11EdgeS005G001082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P07LogP1 : Rat := ((32386009274388797186329 : Rat) / 845573113036816023019801)
def q11EdgeS005G001082P07LogP2 : Rat := ((1048853596720797185640463363282389347144496241 : Rat) / 714993889490772047387621003972020517143238079601)
def q11EdgeS005G001082P07LogP3 : Rat := ((33968182310875784970101243719695566514956461827130202403098917089289 : Rat) / 604579608939013336377443525982993275688516972083626693606019504037179401)
def q11EdgeS005G001082P07LogP4 : Rat := ((1100093867354152656810907706197189464558544950661136460486583932284131773300768417663130081 : Rat) / 511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201)
def q11EdgeS005G001082P07LogP5 : Rat := ((35627650190829827186214878938002266146294101748325522183609361767699977532281722665398444256975421674855921862649 : Rat) / 432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001)
def q11EdgeS005G001082P07LogP6 : Rat := ((1153837409504894583158280890970578318513587664662674932059542923714119497987012721600677665151238067004750491036462171313487407998525521 : Rat) / 365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801)
theorem q11EdgeS005G001082P07LogH6_exact : hsum (q11EdgeS005G001082P07LogY ^ 2) 6 0 = q11EdgeS005G001082P07LogH6 := by
  have hBridge1 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge8 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082P07LogH5_exact : hsum (q11EdgeS005G001082P07LogY ^ 2) 5 1 = q11EdgeS005G001082P07LogH5 := by
  have hBridge1 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge8 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32386009274388797186329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 845573113036816023019801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH6)) = q11EdgeS005G001082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 5 0 q11EdgeS005G001082P07LogH6 q11EdgeS005G001082P07LogH5 q11EdgeS005G001082P07LogH6_exact hBridge32
theorem q11EdgeS005G001082P07LogH4_exact : hsum (q11EdgeS005G001082P07LogY ^ 2) 4 2 = q11EdgeS005G001082P07LogH4 := by
  have hBridge1 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge8 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P07LogH4 = N3.frac (9592778326874475427894772) (83711738190644786278960299) := by simp only [q11EdgeS005G001082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9301304243404976253217811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32386009274388797186329 : Int) * (1 : Int) * (9301304243404976253217811 : Int) = (32386009274388797186329 : Int) * 845573113036816023019801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH5) = N3.frac (32386009274388797186329) (9301304243404976253217811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9301304243404976253217811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (83711738190644786278960299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9301304243404976253217811 + (32386009274388797186329 : Int) * 9) * (83711738190644786278960299 : Int) = (9592778326874475427894772 : Int) * 9 * 9301304243404976253217811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH5)) = N3.frac (9592778326874475427894772) (83711738190644786278960299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83711738190644786278960299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (83711738190644786278960299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9592778326874475427894772 : Int) * 83711738190644786278960299 = (9592778326874475427894772 : Int) * 83711738190644786278960299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH5)) = q11EdgeS005G001082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 4 1 q11EdgeS005G001082P07LogH5 q11EdgeS005G001082P07LogH4 q11EdgeS005G001082P07LogH5_exact hBridge32
theorem q11EdgeS005G001082P07LogH3_exact : hsum (q11EdgeS005G001082P07LogY ^ 2) 3 3 = q11EdgeS005G001082P07LogH3 := by
  have hBridge1 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge8 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P07LogH3 = N3.frac (72959097714615620960424242081284773242894992684415) (495490765417105028839621355752610218380263989163493) := by simp only [q11EdgeS005G001082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P07LogH4 = N3.frac (9592778326874475427894772) (83711738190644786278960299) := by simp only [q11EdgeS005G001082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (83711738190644786278960299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70784395059586432691374479393230031197180569880499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32386009274388797186329 : Int) * (9592778326874475427894772 : Int) * (70784395059586432691374479393230031197180569880499 : Int) = (310671807861312609864251812579248863673488971988 : Int) * 845573113036816023019801 * 83711738190644786278960299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH4) = N3.frac (310671807861312609864251812579248863673488971988) (70784395059586432691374479393230031197180569880499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70784395059586432691374479393230031197180569880499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (495490765417105028839621355752610218380263989163493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70784395059586432691374479393230031197180569880499 + (310671807861312609864251812579248863673488971988 : Int) * 7) * (495490765417105028839621355752610218380263989163493 : Int) = (72959097714615620960424242081284773242894992684415 : Int) * 7 * 70784395059586432691374479393230031197180569880499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH4)) = N3.frac (72959097714615620960424242081284773242894992684415) (495490765417105028839621355752610218380263989163493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (495490765417105028839621355752610218380263989163493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (495490765417105028839621355752610218380263989163493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72959097714615620960424242081284773242894992684415 : Int) * 495490765417105028839621355752610218380263989163493 = (72959097714615620960424242081284773242894992684415 : Int) * 495490765417105028839621355752610218380263989163493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH4)) = q11EdgeS005G001082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 3 2 q11EdgeS005G001082P07LogH4 q11EdgeS005G001082P07LogH3 q11EdgeS005G001082P07LogH4_exact hBridge32
theorem q11EdgeS005G001082P07LogH2_exact : hsum (q11EdgeS005G001082P07LogY ^ 2) 2 4 = q11EdgeS005G001082P07LogH2 := by
  have hBridge1 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge8 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P07LogH2 = N3.frac (430787939070919142097958930599554709202456012486112572185525584251012137568) (2094868344973681210547841817531071700260711308269766493344857581488826624465) := by simp only [q11EdgeS005G001082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P07LogH3 = N3.frac (72959097714615620960424242081284773242894992684415) (495490765417105028839621355752610218380263989163493) := by simp only [q11EdgeS005G001082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (495490765417105028839621355752610218380263989163493 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (418973668994736242109568363506214340052142261653953298668971516297765324893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32386009274388797186329 : Int) * (72959097714615620960424242081284773242894992684415 : Int) * (418973668994736242109568363506214340052142261653953298668971516297765324893 : Int) = (2362854015236579997678113418668073830062750166431854703310813590649362535 : Int) * 845573113036816023019801 * 495490765417105028839621355752610218380263989163493 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH3) = N3.frac (2362854015236579997678113418668073830062750166431854703310813590649362535) (418973668994736242109568363506214340052142261653953298668971516297765324893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (418973668994736242109568363506214340052142261653953298668971516297765324893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2094868344973681210547841817531071700260711308269766493344857581488826624465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 418973668994736242109568363506214340052142261653953298668971516297765324893 + (2362854015236579997678113418668073830062750166431854703310813590649362535 : Int) * 5) * (2094868344973681210547841817531071700260711308269766493344857581488826624465 : Int) = (430787939070919142097958930599554709202456012486112572185525584251012137568 : Int) * 5 * 418973668994736242109568363506214340052142261653953298668971516297765324893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH3)) = N3.frac (430787939070919142097958930599554709202456012486112572185525584251012137568) (2094868344973681210547841817531071700260711308269766493344857581488826624465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2094868344973681210547841817531071700260711308269766493344857581488826624465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2094868344973681210547841817531071700260711308269766493344857581488826624465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (430787939070919142097958930599554709202456012486112572185525584251012137568 : Int) * 2094868344973681210547841817531071700260711308269766493344857581488826624465 = (430787939070919142097958930599554709202456012486112572185525584251012137568 : Int) * 2094868344973681210547841817531071700260711308269766493344857581488826624465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH3)) = q11EdgeS005G001082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 2 3 q11EdgeS005G001082P07LogH3 q11EdgeS005G001082P07LogH2 q11EdgeS005G001082P07LogH3_exact hBridge32
theorem q11EdgeS005G001082P07LogH1_exact : hsum (q11EdgeS005G001082P07LogY ^ 2) 1 5 = q11EdgeS005G001082P07LogH1 := by
  have hBridge1 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge8 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P07LogH1 = N3.frac (604406284810605038579820700799152960965577393978693618866675137400310957202064165748047552505585027) (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465) := by simp only [q11EdgeS005G001082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P07LogH2 = N3.frac (430787939070919142097958930599554709202456012486112572185525584251012137568) (2094868344973681210547841817531071700260711308269766493344857581488826624465) := by simp only [q11EdgeS005G001082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2094868344973681210547841817531071700260711308269766493344857581488826624465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32386009274388797186329 : Int) * (430787939070919142097958930599554709202456012486112572185525584251012137568 : Int) * (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 : Int) = (13951502190045623418303863791703854158812018215910518260279415480370432684500649159588866276907872 : Int) * 845573113036816023019801 * 2094868344973681210547841817531071700260711308269766493344857581488826624465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH2) = N3.frac (13951502190045623418303863791703854158812018215910518260279415480370432684500649159588866276907872) (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 + (13951502190045623418303863791703854158812018215910518260279415480370432684500649159588866276907872 : Int) * 3) * (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 : Int) = (604406284810605038579820700799152960965577393978693618866675137400310957202064165748047552505585027 : Int) * 3 * 1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH2)) = N3.frac (604406284810605038579820700799152960965577393978693618866675137400310957202064165748047552505585027) (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (604406284810605038579820700799152960965577393978693618866675137400310957202064165748047552505585027 : Int) * 1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 = (604406284810605038579820700799152960965577393978693618866675137400310957202064165748047552505585027 : Int) * 1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH2)) = q11EdgeS005G001082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 1 4 q11EdgeS005G001082P07LogH2 q11EdgeS005G001082P07LogH1 q11EdgeS005G001082P07LogH2_exact hBridge32
theorem q11EdgeS005G001082P07LogH0_exact : hsum (q11EdgeS005G001082P07LogY ^ 2) 0 6 = q11EdgeS005G001082P07LogH0 := by
  have hBridge1 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge8 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P07LogH0 = N3.frac (1517392373489203889622011030022273476780022110973517887908150300780407284248381553827561899997572506837296047282761475534348) (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465) := by simp only [q11EdgeS005G001082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P07LogH1 = N3.frac (604406284810605038579820700799152960965577393978693618866675137400310957202064165748047552505585027) (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465) := by simp only [q11EdgeS005G001082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32386009274388797186329 : Int) * (604406284810605038579820700799152960965577393978693618866675137400310957202064165748047552505585027 : Int) * (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 : Int) = (19574307545375131575931128454998491787723769109128628956822566754982204913634407539749172468792636205157006750555671495883 : Int) * 845573113036816023019801 * 1771364347861678245484550511022347320420296127288349301819187165759821573552690549765376058686031465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH1) = N3.frac (19574307545375131575931128454998491787723769109128628956822566754982204913634407539749172468792636205157006750555671495883) (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 + (19574307545375131575931128454998491787723769109128628956822566754982204913634407539749172468792636205157006750555671495883 : Int) * 1) * (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 : Int) = (1517392373489203889622011030022273476780022110973517887908150300780407284248381553827561899997572506837296047282761475534348 : Int) * 1 * 1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH1)) = N3.frac (1517392373489203889622011030022273476780022110973517887908150300780407284248381553827561899997572506837296047282761475534348) (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1517392373489203889622011030022273476780022110973517887908150300780407284248381553827561899997572506837296047282761475534348 : Int) * 1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 = (1517392373489203889622011030022273476780022110973517887908150300780407284248381553827561899997572506837296047282761475534348 : Int) * 1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P07LogY ^ 2) * q11EdgeS005G001082P07LogH1)) = q11EdgeS005G001082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 0 5 q11EdgeS005G001082P07LogH1 q11EdgeS005G001082P07LogH0 q11EdgeS005G001082P07LogH1_exact hBridge32
theorem q11EdgeS005G001082P07LogP0_exact : (q11EdgeS005G001082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P07LogP0 := by
  have hBridge1 : q11EdgeS005G001082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082P07LogP1_exact : (q11EdgeS005G001082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P07LogP1 := by
  have hBridge1 : q11EdgeS005G001082P07LogP1 = N3.frac (32386009274388797186329) (845573113036816023019801) := by simp only [q11EdgeS005G001082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge10 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (32386009274388797186329 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 1 * 845573113036816023019801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P07LogP0 * (q11EdgeS005G001082P07LogY ^ 2)) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32386009274388797186329 : Int) * 845573113036816023019801 = (32386009274388797186329 : Int) * 845573113036816023019801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P07LogP0 * (q11EdgeS005G001082P07LogY ^ 2)) = q11EdgeS005G001082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 0 q11EdgeS005G001082P07LogP0 q11EdgeS005G001082P07LogP1 q11EdgeS005G001082P07LogP0_exact hBridge19
theorem q11EdgeS005G001082P07LogP2_exact : (q11EdgeS005G001082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P07LogP2 := by
  have hBridge1 : q11EdgeS005G001082P07LogP2 = N3.frac (1048853596720797185640463363282389347144496241) (714993889490772047387621003972020517143238079601) := by simp only [q11EdgeS005G001082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P07LogP1 = N3.frac (32386009274388797186329) (845573113036816023019801) := by simp only [q11EdgeS005G001082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge10 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge9.trans hBridge8
  have hInt11 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (714993889490772047387621003972020517143238079601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32386009274388797186329 : Int) * (32386009274388797186329 : Int) * (714993889490772047387621003972020517143238079601 : Int) = (1048853596720797185640463363282389347144496241 : Int) * 845573113036816023019801 * 845573113036816023019801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P07LogP1 * (q11EdgeS005G001082P07LogY ^ 2)) = N3.frac (1048853596720797185640463363282389347144496241) (714993889490772047387621003972020517143238079601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (714993889490772047387621003972020517143238079601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (714993889490772047387621003972020517143238079601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1048853596720797185640463363282389347144496241 : Int) * 714993889490772047387621003972020517143238079601 = (1048853596720797185640463363282389347144496241 : Int) * 714993889490772047387621003972020517143238079601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P07LogP1 * (q11EdgeS005G001082P07LogY ^ 2)) = q11EdgeS005G001082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 1 q11EdgeS005G001082P07LogP1 q11EdgeS005G001082P07LogP2 q11EdgeS005G001082P07LogP1_exact hBridge19
theorem q11EdgeS005G001082P07LogP3_exact : (q11EdgeS005G001082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P07LogP3 := by
  have hBridge1 : q11EdgeS005G001082P07LogP3 = N3.frac (33968182310875784970101243719695566514956461827130202403098917089289) (604579608939013336377443525982993275688516972083626693606019504037179401) := by simp only [q11EdgeS005G001082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P07LogP2 = N3.frac (1048853596720797185640463363282389347144496241) (714993889490772047387621003972020517143238079601) := by simp only [q11EdgeS005G001082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge10 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge9.trans hBridge8
  have hInt11 : (714993889490772047387621003972020517143238079601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (604579608939013336377443525982993275688516972083626693606019504037179401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1048853596720797185640463363282389347144496241 : Int) * (32386009274388797186329 : Int) * (604579608939013336377443525982993275688516972083626693606019504037179401 : Int) = (33968182310875784970101243719695566514956461827130202403098917089289 : Int) * 714993889490772047387621003972020517143238079601 * 845573113036816023019801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P07LogP2 * (q11EdgeS005G001082P07LogY ^ 2)) = N3.frac (33968182310875784970101243719695566514956461827130202403098917089289) (604579608939013336377443525982993275688516972083626693606019504037179401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (604579608939013336377443525982993275688516972083626693606019504037179401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (604579608939013336377443525982993275688516972083626693606019504037179401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33968182310875784970101243719695566514956461827130202403098917089289 : Int) * 604579608939013336377443525982993275688516972083626693606019504037179401 = (33968182310875784970101243719695566514956461827130202403098917089289 : Int) * 604579608939013336377443525982993275688516972083626693606019504037179401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P07LogP2 * (q11EdgeS005G001082P07LogY ^ 2)) = q11EdgeS005G001082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 2 q11EdgeS005G001082P07LogP2 q11EdgeS005G001082P07LogP3 q11EdgeS005G001082P07LogP2_exact hBridge19
theorem q11EdgeS005G001082P07LogP4_exact : (q11EdgeS005G001082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P07LogP4 := by
  have hBridge1 : q11EdgeS005G001082P07LogP4 = N3.frac (1100093867354152656810907706197189464558544950661136460486583932284131773300768417663130081) (511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201) := by simp only [q11EdgeS005G001082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P07LogP3 = N3.frac (33968182310875784970101243719695566514956461827130202403098917089289) (604579608939013336377443525982993275688516972083626693606019504037179401) := by simp only [q11EdgeS005G001082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge10 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge9.trans hBridge8
  have hInt11 : (604579608939013336377443525982993275688516972083626693606019504037179401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33968182310875784970101243719695566514956461827130202403098917089289 : Int) * (32386009274388797186329 : Int) * (511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201 : Int) = (1100093867354152656810907706197189464558544950661136460486583932284131773300768417663130081 : Int) * 604579608939013336377443525982993275688516972083626693606019504037179401 * 845573113036816023019801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P07LogP3 * (q11EdgeS005G001082P07LogY ^ 2)) = N3.frac (1100093867354152656810907706197189464558544950661136460486583932284131773300768417663130081) (511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1100093867354152656810907706197189464558544950661136460486583932284131773300768417663130081 : Int) * 511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201 = (1100093867354152656810907706197189464558544950661136460486583932284131773300768417663130081 : Int) * 511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P07LogP3 * (q11EdgeS005G001082P07LogY ^ 2)) = q11EdgeS005G001082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 3 q11EdgeS005G001082P07LogP3 q11EdgeS005G001082P07LogP4 q11EdgeS005G001082P07LogP3_exact hBridge19
theorem q11EdgeS005G001082P07LogP5_exact : (q11EdgeS005G001082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P07LogP5 := by
  have hBridge1 : q11EdgeS005G001082P07LogP5 = N3.frac (35627650190829827186214878938002266146294101748325522183609361767699977532281722665398444256975421674855921862649) (432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001) := by simp only [q11EdgeS005G001082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P07LogP4 = N3.frac (1100093867354152656810907706197189464558544950661136460486583932284131773300768417663130081) (511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201) := by simp only [q11EdgeS005G001082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge10 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge9.trans hBridge8
  have hInt11 : (511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1100093867354152656810907706197189464558544950661136460486583932284131773300768417663130081 : Int) * (32386009274388797186329 : Int) * (432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001 : Int) = (35627650190829827186214878938002266146294101748325522183609361767699977532281722665398444256975421674855921862649 : Int) * 511216262009142350789192066673116109789407251742669351174368590406874913002219494881782412319201 * 845573113036816023019801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P07LogP4 * (q11EdgeS005G001082P07LogY ^ 2)) = N3.frac (35627650190829827186214878938002266146294101748325522183609361767699977532281722665398444256975421674855921862649) (432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35627650190829827186214878938002266146294101748325522183609361767699977532281722665398444256975421674855921862649 : Int) * 432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001 = (35627650190829827186214878938002266146294101748325522183609361767699977532281722665398444256975421674855921862649 : Int) * 432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P07LogP4 * (q11EdgeS005G001082P07LogY ^ 2)) = q11EdgeS005G001082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 4 q11EdgeS005G001082P07LogP4 q11EdgeS005G001082P07LogP5 q11EdgeS005G001082P07LogP4_exact hBridge19
theorem q11EdgeS005G001082P07LogP6_exact : (q11EdgeS005G001082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P07LogP6 := by
  have hBridge1 : q11EdgeS005G001082P07LogP6 = N3.frac (1153837409504894583158280890970578318513587664662674932059542923714119497987012721600677665151238067004750491036462171313487407998525521) (365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801) := by simp only [q11EdgeS005G001082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P07LogP5 = N3.frac (35627650190829827186214878938002266146294101748325522183609361767699977532281722665398444256975421674855921862649) (432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001) := by simp only [q11EdgeS005G001082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge10 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge9.trans hBridge8
  have hInt11 : (432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (35627650190829827186214878938002266146294101748325522183609361767699977532281722665398444256975421674855921862649 : Int) * (32386009274388797186329 : Int) * (365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801 : Int) = (1153837409504894583158280890970578318513587664662674932059542923714119497987012721600677665151238067004750491036462171313487407998525521 : Int) * 432270726102115081687180346772662333331110632572695312828666012705750383646391672810335563500369371033806360903955499001 * 845573113036816023019801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P07LogP5 * (q11EdgeS005G001082P07LogY ^ 2)) = N3.frac (1153837409504894583158280890970578318513587664662674932059542923714119497987012721600677665151238067004750491036462171313487407998525521) (365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1153837409504894583158280890970578318513587664662674932059542923714119497987012721600677665151238067004750491036462171313487407998525521 : Int) * 365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801 = (1153837409504894583158280890970578318513587664662674932059542923714119497987012721600677665151238067004750491036462171313487407998525521 : Int) * 365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P07LogP5 * (q11EdgeS005G001082P07LogY ^ 2)) = q11EdgeS005G001082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07LogY ^ 2) 5 q11EdgeS005G001082P07LogP5 q11EdgeS005G001082P07LogP6 q11EdgeS005G001082P07LogP5_exact hBridge19
def q11EdgeS005G001082P07LogPositive : QI := ⟨((326138140083 : Rat) / 1099511627776), ((163069071455 : Rat) / 549755813888)⟩
theorem q11EdgeS005G001082P07LogPositive_exact : logPos q11EdgeS005G001082P07LogArgument q11EdgeS005G001082P07LogK = q11EdgeS005G001082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082P07LogArgument q11EdgeS005G001082P07LogK q11EdgeS005G001082P07LogDown q11EdgeS005G001082P07LogUp q11EdgeS005G001082P07LogY q11EdgeS005G001082P07LogH0 q11EdgeS005G001082P07LogP6 q11EdgeS005G001082P07LogPositive
    q11EdgeS005G001082P07LogDown_exact q11EdgeS005G001082P07LogUp_exact q11EdgeS005G001082P07LogY_exact q11EdgeS005G001082P07LogH0_exact q11EdgeS005G001082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P07LogDown = N3.frac (369794681211) (549755813888) := by simp only [q11EdgeS005G001082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P07LogUp = N3.frac (739589362423) (1099511627776) := by simp only [q11EdgeS005G001082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P07LogY = N3.frac (-179961132677) (919550495099) := by simp only [q11EdgeS005G001082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082P07LogH0 = N3.frac (1517392373489203889622011030022273476780022110973517887908150300780407284248381553827561899997572506837296047282761475534348) (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465) := by simp only [q11EdgeS005G001082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P07LogP6 = N3.frac (1153837409504894583158280890970578318513587664662674932059542923714119497987012721600677665151238067004750491036462171313487407998525521) (365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801) := by simp only [q11EdgeS005G001082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (369794681211 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (919550495099 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-179961132677 : Int) * 1 < (0 : Int) * 919550495099 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G001082P07LogY) = N3.frac (179961132677) (919550495099) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-179961132677) (919550495099))
  have hInt18 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-179961132677 : Int) * (1517392373489203889622011030022273476780022110973517887908150300780407284248381553827561899997572506837296047282761475534348 : Int) * (1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035 : Int) = (-273071650248558558607371190353395787419987637855898870259271450268400331922720245030881284264893351880874123616980703233581089898689596 : Int) * 919550495099 * 1497818065943828758046079901567274984992298341864389258951327734025425079334747146287812727528779870632139040532205804038465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogH0) = N3.frac (-273071650248558558607371190353395787419987637855898870259271450268400331922720245030881284264893351880874123616980703233581089898689596) (1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-273071650248558558607371190353395787419987637855898870259271450268400331922720245030881284264893351880874123616980703233581089898689596 : Int) * (1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035 : Int) = (-546143300497117117214742380706791574839975275711797740518542900536800663845440490061762568529786703761748247233961406467162179797379192 : Int) * 1 * 1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogH0)) = N3.frac (-546143300497117117214742380706791574839975275711797740518542900536800663845440490061762568529786703761748247233961406467162179797379192) (1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (336110881801522476867991458024313435673024270556291610903903761931357226828778975635697747178503071710424937086295631648505909468548259293298418595369656299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (179961132677 : Int) * (1153837409504894583158280890970578318513587664662674932059542923714119497987012721600677665151238067004750491036462171313487407998525521 : Int) * (336110881801522476867991458024313435673024270556291610903903761931357226828778975635697747178503071710424937086295631648505909468548259293298418595369656299 : Int) = (207645887139596314960645997111190016081443315147630227898089364958493148595473430814866417111392533047054919106693668056438010790391482305051549717 : Int) * 919550495099 * 365516503544850294509439939856569683677049047613490496995674177445563207773237312069683844043392495971772686594106107980170686307456515858718801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) = N3.frac (207645887139596314960645997111190016081443315147630227898089364958493148595473430814866417111392533047054919106693668056438010790391482305051549717) (336110881801522476867991458024313435673024270556291610903903761931357226828778975635697747178503071710424937086295631648505909468548259293298418595369656299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (919550495099 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-179961132677 : Int) * (-179961132677 : Int) * (845573113036816023019801 : Int) = (32386009274388797186329 : Int) * 919550495099 * 919550495099 := by decide +kernel
  have hBridge37 : (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) = N3.frac (32386009274388797186329) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G001082P07LogY ^ 2) = (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogY) := pow_two q11EdgeS005G001082P07LogY
  have hBridge39 : (q11EdgeS005G001082P07LogY ^ 2) = N3.frac (32386009274388797186329) (845573113036816023019801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 845573113036816023019801 - (32386009274388797186329 : Int) * 1) * (845573113036816023019801 : Int) = (813187103762427225833472 : Int) * 1 * 845573113036816023019801 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2)) = N3.frac (813187103762427225833472) (845573113036816023019801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (336110881801522476867991458024313435673024270556291610903903761931357226828778975635697747178503071710424937086295631648505909468548259293298418595369656299 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (845573113036816023019801 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (323237612811034647625943026712511607377048392524165580558546653182284696713057219165997714549694288574642460900654767596160889191514274393222502005476425728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (813187103762427225833472 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (207645887139596314960645997111190016081443315147630227898089364958493148595473430814866417111392533047054919106693668056438010790391482305051549717 : Int) * 845573113036816023019801 * (323237612811034647625943026712511607377048392524165580558546653182284696713057219165997714549694288574642460900654767596160889191514274393222502005476425728 : Int) = (207645887139596314960645997111190016081443315147630227898089364958493148595473430814866417111392533047054919106693668056438010790391482305051549717 : Int) * 336110881801522476867991458024313435673024270556291610903903761931357226828778975635697747178503071710424937086295631648505909468548259293298418595369656299 * (813187103762427225833472 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) / ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2))) = N3.frac (207645887139596314960645997111190016081443315147630227898089364958493148595473430814866417111392533047054919106693668056438010790391482305051549717) (323237612811034647625943026712511607377048392524165580558546653182284696713057219165997714549694288574642460900654767596160889191514274393222502005476425728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (323237612811034647625943026712511607377048392524165580558546653182284696713057219165997714549694288574642460900654767596160889191514274393222502005476425728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (161618806405517323812971513356255803688524196262082790279273326591142348356528609582998857274847144287321230450327383798080444595757137196611251002738212864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (207645887139596314960645997111190016081443315147630227898089364958493148595473430814866417111392533047054919106693668056438010790391482305051549717 : Int) * (161618806405517323812971513356255803688524196262082790279273326591142348356528609582998857274847144287321230450327383798080444595757137196611251002738212864 : Int) = (207645887139596314960645997111190016081443315147630227898089364958493148595473430814866417111392533047054919106693668056438010790391482305051549717 : Int) * 1 * 323237612811034647625943026712511607377048392524165580558546653182284696713057219165997714549694288574642460900654767596160889191514274393222502005476425728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) / ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2)))) = N3.frac (207645887139596314960645997111190016081443315147630227898089364958493148595473430814866417111392533047054919106693668056438010790391482305051549717) (161618806405517323812971513356255803688524196262082790279273326591142348356528609582998857274847144287321230450327383798080444595757137196611251002738212864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G001082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G001082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G001082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((739589362423 : Int) * 549755813888 - (369794681211 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G001082P07LogUp - q11EdgeS005G001082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (739589362422 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (369794681211 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (739589362422 : Int) = (1 : Int) * 1099511627776 * (369794681211 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P07LogUp - q11EdgeS005G001082P07LogDown) / q11EdgeS005G001082P07LogDown) = N3.frac (1) (739589362422) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (161618806405517323812971513356255803688524196262082790279273326591142348356528609582998857274847144287321230450327383798080444595757137196611251002738212864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-546143300497117117214742380706791574839975275711797740518542900536800663845440490061762568529786703761748247233961406467162179797379192 : Int) * 161618806405517323812971513356255803688524196262082790279273326591142348356528609582998857274847144287321230450327383798080444595757137196611251002738212864 - (207645887139596314960645997111190016081443315147630227898089364958493148595473430814866417111392533047054919106693668056438010790391482305051549717 : Int) * 1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035) * (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 : Int) = (-74019448368248274630420586877587442246808732513863066250312803744230597828083840091483535726769529881280081884704764932189858876691853775206537387231778242239 : Int) * 1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035 * 161618806405517323812971513356255803688524196262082790279273326591142348356528609582998857274847144287321230450327383798080444595757137196611251002738212864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) / ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2))))) = N3.frac (-74019448368248274630420586877587442246808732513863066250312803744230597828083840091483535726769529881280081884704764932189858876691853775206537387231778242239) (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G001082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-74019448368248274630420586877587442246808732513863066250312803744230597828083840091483535726769529881280081884704764932189858876691853775206537387231778242239 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920) * (17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000 : Int) = (5280508300299083851090535501965927107650880504051031972193183670807424407225400398060330795064617095987113089154332348338493927451033200575668974218771244159559469225055089 : Int) * 186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) / ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2))))) + ((q11EdgeS005G001082P07LogK : Rat) * L2.lo)) = N3.frac (5280508300299083851090535501965927107650880504051031972193183670807424407225400398060330795064617095987113089154332348338493927451033200575668974218771244159559469225055089) (17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (161618806405517323812971513356255803688524196262082790279273326591142348356528609582998857274847144287321230450327383798080444595757137196611251002738212864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-546143300497117117214742380706791574839975275711797740518542900536800663845440490061762568529786703761748247233961406467162179797379192 : Int) * 161618806405517323812971513356255803688524196262082790279273326591142348356528609582998857274847144287321230450327383798080444595757137196611251002738212864 + (207645887139596314960645997111190016081443315147630227898089364958493148595473430814866417111392533047054919106693668056438010790391482305051549717 : Int) * 1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035) * (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 : Int) = (-74019447888586275337953099318495188919959795365729008259286977299644164773964666835939910544428106353963330546007901795727485666320048849402213262562698395969 : Int) * 1377319344106874365184947053342300898505945734963315901785951135366489419956198091922935573548883116811168624822796675558131864389983035 * 161618806405517323812971513356255803688524196262082790279273326591142348356528609582998857274847144287321230450327383798080444595757137196611251002738212864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) / ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2))))) = N3.frac (-74019447888586275337953099318495188919959795365729008259286977299644164773964666835939910544428106353963330546007901795727485666320048849402213262562698395969) (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (739589362422 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-74019447888586275337953099318495188919959795365729008259286977299644164773964666835939910544428106353963330546007901795727485666320048849402213262562698395969 : Int) * 739589362422 + (1 : Int) * 186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920) * (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 : Int) = (-74019447888333878898952045634132517620307667372023431632376337275840968694235466151863456973983024325559812438529266401544863564270781696147365939882385932609 : Int) * 186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 * 739589362422 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) / ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2))))) + ((q11EdgeS005G001082P07LogUp - q11EdgeS005G001082P07LogDown) / q11EdgeS005G001082P07LogDown)) = N3.frac (-74019447888333878898952045634132517620307667372023431632376337275840968694235466151863456973983024325559812438529266401544863564270781696147365939882385932609) (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G001082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-74019447888333878898952045634132517620307667372023431632376337275840968694235466151863456973983024325559812438529266401544863564270781696147365939882385932609 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920) * (17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000 : Int) = (5280508346067287179381018115038636871702799224274087818521605446155356722729563628177446594504838510532995612340820212098188154058470354138782602687999206948340253346393231 : Int) * 186669721398372509003982097926475453260245446682705622772560692212769412351790544068363680152448451651856021170128128286782913508099493462085994908162635857920 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) / ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2))))) + ((q11EdgeS005G001082P07LogUp - q11EdgeS005G001082P07LogDown) / q11EdgeS005G001082P07LogDown)) + ((q11EdgeS005G001082P07LogK : Rat) * L2.hi)) = N3.frac (5280508346067287179381018115038636871702799224274087818521605446155356722729563628177446594504838510532995612340820212098188154058470354138782602687999206948340253346393231) (17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (326138140083 : Int) * 17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000 ≤ (5280508300299083851090535501965927107650880504051031972193183670807424407225400398060330795064617095987113089154332348338493927451033200575668974218771244159559469225055089 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (5280508300299083851090535501965927107650880504051031972193183670807424407225400398060330795064617095987113089154332348338493927451033200575668974218771244159559469225055089 : Int) * 1099511627776 < ((326138140083 : Int)+1) * 17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) / ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2))))) + ((q11EdgeS005G001082P07LogK : Rat) * L2.lo))) = N3.frac (326138140083) 1099511627776 := root129_rdn_cert (326138140083 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((326138142910 : Int)-1) * 17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000 < (5280508346067287179381018115038636871702799224274087818521605446155356722729563628177446594504838510532995612340820212098188154058470354138782602687999206948340253346393231 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (5280508346067287179381018115038636871702799224274087818521605446155356722729563628177446594504838510532995612340820212098188154058470354138782602687999206948340253346393231 : Int) * 1099511627776 ≤ (326138142910 : Int) * 17802211894833804035566530029914422346138519924421846654182500096585217700175337225757949843640179791627504460346997097662249899682950350006675234619392000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) / ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2))))) + ((q11EdgeS005G001082P07LogUp - q11EdgeS005G001082P07LogDown) / q11EdgeS005G001082P07LogDown)) + ((q11EdgeS005G001082P07LogK : Rat) * L2.hi))) = N3.frac (326138142910) 1099511627776 := root129_rup_cert (326138142910 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G001082P07LogPositive.lo = N3.frac (326138140083) (1099511627776) := by simp only [q11EdgeS005G001082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G001082P07LogPositive.hi = N3.frac (163069071455) (549755813888) := by simp only [q11EdgeS005G001082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (326138140083 : Int) * 1099511627776 = (326138140083 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) / ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2))))) + ((q11EdgeS005G001082P07LogK : Rat) * L2.lo))) = q11EdgeS005G001082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (326138142910 : Int) * 549755813888 = (163069071455 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G001082P07LogY * q11EdgeS005G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P07LogY) * q11EdgeS005G001082P07LogP6) / ((1 : Rat) - (q11EdgeS005G001082P07LogY ^ 2))))) + ((q11EdgeS005G001082P07LogUp - q11EdgeS005G001082P07LogDown) / q11EdgeS005G001082P07LogDown)) + ((q11EdgeS005G001082P07LogK : Rat) * L2.hi))) = q11EdgeS005G001082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G001082P07LogValue : QI := ⟨((326138140083 : Rat) / 1099511627776), ((163069071455 : Rat) / 549755813888)⟩
theorem q11EdgeS005G001082P07LogValue_exact : logI q11EdgeS005G001082P07LogArgument = q11EdgeS005G001082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082P07LogArgument q11EdgeS005G001082P07LogK q11EdgeS005G001082P07LogPositive q11EdgeS005G001082P07LogValue q11EdgeS005G001082P07LogK_exact q11EdgeS005G001082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P07LogArgument = N3.frac (1218037121541619299509013944978793008247929) (905398350925224966333955040092360969140625) := by simp only [q11EdgeS005G001082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (905398350925224966333955040092360969140625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 905398350925224966333955040092360969140625 < (1218037121541619299509013944978793008247929 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P07LogPositive.lo = N3.frac (326138140083) (1099511627776) := by simp only [q11EdgeS005G001082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082P07LogPositive.hi = N3.frac (163069071455) (549755813888) := by simp only [q11EdgeS005G001082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082P07LogValue.lo = N3.frac (326138140083) (1099511627776) := by simp only [q11EdgeS005G001082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082P07LogValue.hi = N3.frac (163069071455) (549755813888) := by simp only [q11EdgeS005G001082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (326138140083 : Int) * 1099511627776 = (326138140083 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P07LogPositive.lo = q11EdgeS005G001082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (163069071455 : Int) * 549755813888 = (163069071455 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082P07LogPositive.hi = q11EdgeS005G001082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082P07AtanMagnitude : Rat := ((384491308170525666827 : Rat) / 1034506430856250000000)
def q11EdgeS005G001082P07AtanReduced : Rat := ((384491308170525666827 : Rat) / 1034506430856250000000)
def q11EdgeS005G001082P07AtanRatio : Rat := ((503458801825852667308 : Rat) / 4522517031595525666827)
def q11EdgeS005G001082P07AtanDown : Rat := ((122400601887 : Rat) / 1099511627776)
def q11EdgeS005G001082P07AtanUp : Rat := ((3825018809 : Rat) / 34359738368)
def q11EdgeS005G001082P07AtanIndex : Nat := 1
theorem q11EdgeS005G001082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082P07AtanArgument = q11EdgeS005G001082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082P07AtanArgument = N3.frac (384491308170525666827) (1034506430856250000000) := by simp only [q11EdgeS005G001082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1034506430856250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1034506430856250000000 ≤ (384491308170525666827 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P07AtanMagnitude = N3.frac (384491308170525666827) (1034506430856250000000) := by simp only [q11EdgeS005G001082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1034506430856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1034506430856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (384491308170525666827 : Int) * 1034506430856250000000 = (384491308170525666827 : Int) * 1034506430856250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P07AtanArgument = q11EdgeS005G001082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082P07AtanMagnitude = q11EdgeS005G001082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G001082P07AtanMagnitude = N3.frac (384491308170525666827) (1034506430856250000000) := by simp only [q11EdgeS005G001082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1034506430856250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (384491308170525666827 : Int) * 1 ≤ (1 : Int) * 1034506430856250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G001082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P07AtanReduced = N3.frac (384491308170525666827) (1034506430856250000000) := by simp only [q11EdgeS005G001082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1034506430856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1034506430856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (384491308170525666827 : Int) * 1034506430856250000000 = (384491308170525666827 : Int) * 1034506430856250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P07AtanMagnitude = q11EdgeS005G001082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P07AtanIndex_exact : atIdx q11EdgeS005G001082P07AtanReduced = q11EdgeS005G001082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G001082P07AtanReduced = N3.frac (384491308170525666827) (1034506430856250000000) := by simp only [q11EdgeS005G001082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1034506430856250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1034506430856250000000 ≤ (384491308170525666827 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1034506430856250000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (384491308170525666827 : Int) * 8 < (3 : Int) * 1034506430856250000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G001082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G001082P07AtanIndex]
theorem q11EdgeS005G001082P07AtanRatio_exact : (q11EdgeS005G001082P07AtanReduced - (q11EdgeS005G001082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082P07AtanReduced * ((q11EdgeS005G001082P07AtanIndex : Rat) / 4)) = q11EdgeS005G001082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G001082P07AtanReduced = N3.frac (384491308170525666827) (1034506430856250000000) := by simp only [q11EdgeS005G001082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G001082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G001082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1034506430856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1034506430856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((384491308170525666827 : Int) * 4 - (1 : Int) * 1034506430856250000000) * (1034506430856250000000 : Int) = (125864700456463166827 : Int) * 1034506430856250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082P07AtanReduced - ((q11EdgeS005G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (125864700456463166827) (1034506430856250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1034506430856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (384491308170525666827 : Int) * (1 : Int) * (4138025723425000000000 : Int) = (384491308170525666827 : Int) * 1034506430856250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P07AtanReduced * ((q11EdgeS005G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (384491308170525666827) (4138025723425000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4138025723425000000000 + (384491308170525666827 : Int) * 1) * (4138025723425000000000 : Int) = (4522517031595525666827 : Int) * 1 * 4138025723425000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082P07AtanReduced * ((q11EdgeS005G001082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4522517031595525666827) (4138025723425000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1034506430856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4522517031595525666827 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4522517031595525666827 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (125864700456463166827 : Int) * 4138025723425000000000 * (4522517031595525666827 : Int) = (503458801825852667308 : Int) * 1034506430856250000000 * (4522517031595525666827 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082P07AtanReduced - ((q11EdgeS005G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P07AtanReduced * ((q11EdgeS005G001082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (503458801825852667308) (4522517031595525666827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082P07AtanRatio = N3.frac (503458801825852667308) (4522517031595525666827) := by simp only [q11EdgeS005G001082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4522517031595525666827 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4522517031595525666827 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (503458801825852667308 : Int) * 4522517031595525666827 = (503458801825852667308 : Int) * 4522517031595525666827 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082P07AtanReduced - ((q11EdgeS005G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P07AtanReduced * ((q11EdgeS005G001082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082P07AtanDown_exact : rdn q11EdgeS005G001082P07AtanRatio = q11EdgeS005G001082P07AtanDown := by
  have hBridge1 : q11EdgeS005G001082P07AtanRatio = N3.frac (503458801825852667308) (4522517031595525666827) := by simp only [q11EdgeS005G001082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4522517031595525666827 : Nat) := by decide +kernel
  have hInt3 : (122400601887 : Int) * 4522517031595525666827 ≤ (503458801825852667308 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (503458801825852667308 : Int) * 1099511627776 < ((122400601887 : Int)+1) * 4522517031595525666827 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082P07AtanRatio) = N3.frac (122400601887) 1099511627776 := root129_rdn_cert (122400601887 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (122400601887 : Int) * 1099511627776 = (122400601887 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082P07AtanRatio) = q11EdgeS005G001082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082P07AtanUp_exact : rup q11EdgeS005G001082P07AtanRatio = q11EdgeS005G001082P07AtanUp := by
  have hBridge1 : q11EdgeS005G001082P07AtanRatio = N3.frac (503458801825852667308) (4522517031595525666827) := by simp only [q11EdgeS005G001082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4522517031595525666827 : Nat) := by decide +kernel
  have hInt3 : ((122400601888 : Int)-1) * 4522517031595525666827 < (503458801825852667308 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (503458801825852667308 : Int) * 1099511627776 ≤ (122400601888 : Int) * 4522517031595525666827 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082P07AtanRatio) = N3.frac (122400601888) 1099511627776 := root129_rup_cert (122400601888 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P07AtanUp = N3.frac (3825018809) (34359738368) := by simp only [q11EdgeS005G001082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (122400601888 : Int) * 34359738368 = (3825018809 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082P07AtanRatio) = q11EdgeS005G001082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082P07AtanH0 : Rat := ((990089656643099563171229454023763452168555576343176598256948178539003754860067903600265697691381643144770748650014248403357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G001082P07AtanH1 : Rat := ((816293879121225655620396578814563126370407000753632571271476225775236357080413735875219377183526761 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G001082P07AtanH2 : Rat := ((134854429631749944139695010861858386751639587842097474959238048115342230557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G001082P07AtanH3 : Rat := ((15923130866227126801160127614318409245718920503431 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G001082P07AtanH4 : Rat := ((13163346849680222110121015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G001082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P07AtanP1 : Rat := ((14981907342299867960769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G001082P07AtanP2 : Rat := ((224457547613258692970241218925891758523071361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G001082P07AtanP3 : Rat := ((3362802180621702615838179312664695600835429949918969246261735436609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G001082P07AtanP4 : Rat := ((50381190680558293177139200500359864438533953625700343247488449296060884265088924698392321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G001082P07AtanP5 : Rat := ((754806330570865974120063457201811504817090484541003950209173297407936994021439866130768184654074685670998854849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G001082P07AtanP6 : Rat := ((11308438505994078224091177982259514717799219620265428725628880833699519227494265655708497915090687069290361355614612492404903857418881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G001082P07AtanH6_exact : hsum (-q11EdgeS005G001082P07AtanDown ^ 2) 6 0 = q11EdgeS005G001082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge8 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (-14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082P07AtanH5_exact : hsum (-q11EdgeS005G001082P07AtanDown ^ 2) 5 1 = q11EdgeS005G001082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge8 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (-14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-14981907342299867960769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH6)) = q11EdgeS005G001082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P07AtanDown ^ 2) 5 0 q11EdgeS005G001082P07AtanH6 q11EdgeS005G001082P07AtanH5 q11EdgeS005G001082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_18e1bd6772ef624a : q11EdgeS005G001082P07AtanH4 = N3.frac (13163346849680222110121015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanH4_exact : hsum (-q11EdgeS005G001082P07AtanDown ^ 2) 4 2 = q11EdgeS005G001082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge8 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (-14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P07AtanH4 = N3.frac (13163346849680222110121015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18e1bd6772ef624a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14981907342299867960769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14981907342299867960769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH5) = N3.frac (-14981907342299867960769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14981907342299867960769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13163346849680222110121015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH5)) = N3.frac (13163346849680222110121015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13163346849680222110121015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13163346849680222110121015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH5)) = q11EdgeS005G001082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P07AtanDown ^ 2) 4 1 q11EdgeS005G001082P07AtanH5 q11EdgeS005G001082P07AtanH4 q11EdgeS005G001082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b5bb472523e32d6 : q11EdgeS005G001082P07AtanH3 = N3.frac (15923130866227126801160127614318409245718920503431) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanH3_exact : hsum (-q11EdgeS005G001082P07AtanDown ^ 2) 3 3 = q11EdgeS005G001082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge8 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (-14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P07AtanH3 = N3.frac (15923130866227126801160127614318409245718920503431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b5bb472523e32d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P07AtanH4 = N3.frac (13163346849680222110121015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18e1bd6772ef624a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14981907342299867960769 : Int) * (13163346849680222110121015 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21912449201829328440057935080100567213762495615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH4) = N3.frac (-21912449201829328440057935080100567213762495615) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21912449201829328440057935080100567213762495615 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15923130866227126801160127614318409245718920503431 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH4)) = N3.frac (15923130866227126801160127614318409245718920503431) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15923130866227126801160127614318409245718920503431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15923130866227126801160127614318409245718920503431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH4)) = q11EdgeS005G001082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P07AtanDown ^ 2) 3 2 q11EdgeS005G001082P07AtanH4 q11EdgeS005G001082P07AtanH3 q11EdgeS005G001082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_23014cf89254fdf1 : q11EdgeS005G001082P07AtanH2 = N3.frac (134854429631749944139695010861858386751639587842097474959238048115342230557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanH2_exact : hsum (-q11EdgeS005G001082P07AtanDown ^ 2) 2 4 = q11EdgeS005G001082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge8 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (-14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P07AtanH2 = N3.frac (134854429631749944139695010861858386751639587842097474959238048115342230557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_23014cf89254fdf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P07AtanH3 = N3.frac (15923130866227126801160127614318409245718920503431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b5bb472523e32d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14981907342299867960769 : Int) * (15923130866227126801160127614318409245718920503431 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-238558871237129847643779339069267793415334443465036963225125876837898439 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH3) = N3.frac (-238558871237129847643779339069267793415334443465036963225125876837898439) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-238558871237129847643779339069267793415334443465036963225125876837898439 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134854429631749944139695010861858386751639587842097474959238048115342230557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH3)) = N3.frac (134854429631749944139695010861858386751639587842097474959238048115342230557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134854429631749944139695010861858386751639587842097474959238048115342230557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134854429631749944139695010861858386751639587842097474959238048115342230557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH3)) = q11EdgeS005G001082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P07AtanDown ^ 2) 2 3 q11EdgeS005G001082P07AtanH3 q11EdgeS005G001082P07AtanH2 q11EdgeS005G001082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_679f15260bfce821 : q11EdgeS005G001082P07AtanH1 = N3.frac (816293879121225655620396578814563126370407000753632571271476225775236357080413735875219377183526761) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanH1_exact : hsum (-q11EdgeS005G001082P07AtanDown ^ 2) 1 5 = q11EdgeS005G001082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge8 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (-14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P07AtanH1 = N3.frac (816293879121225655620396578814563126370407000753632571271476225775236357080413735875219377183526761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_679f15260bfce821
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P07AtanH2 = N3.frac (134854429631749944139695010861858386751639587842097474959238048115342230557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_23014cf89254fdf1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14981907342299867960769 : Int) * (134854429631749944139695010861858386751639587842097474959238048115342230557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2020376569441575367228926020238145917211413451226248386044931078772745781710958627873675429018333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH2) = N3.frac (-2020376569441575367228926020238145917211413451226248386044931078772745781710958627873675429018333) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2020376569441575367228926020238145917211413451226248386044931078772745781710958627873675429018333 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816293879121225655620396578814563126370407000753632571271476225775236357080413735875219377183526761 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH2)) = N3.frac (816293879121225655620396578814563126370407000753632571271476225775236357080413735875219377183526761) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816293879121225655620396578814563126370407000753632571271476225775236357080413735875219377183526761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816293879121225655620396578814563126370407000753632571271476225775236357080413735875219377183526761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH2)) = q11EdgeS005G001082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P07AtanDown ^ 2) 1 4 q11EdgeS005G001082P07AtanH2 q11EdgeS005G001082P07AtanH1 q11EdgeS005G001082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6b8bbd9eb4fee682 : q11EdgeS005G001082P07AtanH0 = N3.frac (990089656643099563171229454023763452168555576343176598256948178539003754860067903600265697691381643144770748650014248403357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanH0_exact : hsum (-q11EdgeS005G001082P07AtanDown ^ 2) 0 6 = q11EdgeS005G001082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge8 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (-14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P07AtanH0 = N3.frac (990089656643099563171229454023763452168555576343176598256948178539003754860067903600265697691381643144770748650014248403357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b8bbd9eb4fee682
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P07AtanH1 = N3.frac (816293879121225655620396578814563126370407000753632571271476225775236357080413735875219377183526761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_679f15260bfce821
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14981907342299867960769 : Int) * (816293879121225655620396578814563126370407000753632571271476225775236357080413735875219377183526761 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4076546420360243846299427197396119448381153896074454182855673729145579616415956332147763321471421958051972559493536546403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH1) = N3.frac (-4076546420360243846299427197396119448381153896074454182855673729145579616415956332147763321471421958051972559493536546403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4076546420360243846299427197396119448381153896074454182855673729145579616415956332147763321471421958051972559493536546403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990089656643099563171229454023763452168555576343176598256948178539003754860067903600265697691381643144770748650014248403357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH1)) = N3.frac (990089656643099563171229454023763452168555576343176598256948178539003754860067903600265697691381643144770748650014248403357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990089656643099563171229454023763452168555576343176598256948178539003754860067903600265697691381643144770748650014248403357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990089656643099563171229454023763452168555576343176598256948178539003754860067903600265697691381643144770748650014248403357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P07AtanDown ^ 2)) * q11EdgeS005G001082P07AtanH1)) = q11EdgeS005G001082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P07AtanDown ^ 2) 0 5 q11EdgeS005G001082P07AtanH1 q11EdgeS005G001082P07AtanH0 q11EdgeS005G001082P07AtanH1_exact hBridge33
theorem q11EdgeS005G001082P07AtanP0_exact : (q11EdgeS005G001082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G001082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7b692c66cb6cfeae : q11EdgeS005G001082P07AtanP1 = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanP1_exact : (q11EdgeS005G001082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G001082P07AtanP1 = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b692c66cb6cfeae
  have hBridge2 : q11EdgeS005G001082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge10 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14981907342299867960769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P07AtanP0 * (q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14981907342299867960769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14981907342299867960769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P07AtanP0 * (q11EdgeS005G001082P07AtanDown ^ 2)) = q11EdgeS005G001082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07AtanDown ^ 2) 0 q11EdgeS005G001082P07AtanP0 q11EdgeS005G001082P07AtanP1 q11EdgeS005G001082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cda822f105d8d697 : q11EdgeS005G001082P07AtanP2 = N3.frac (224457547613258692970241218925891758523071361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanP2_exact : (q11EdgeS005G001082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G001082P07AtanP2 = N3.frac (224457547613258692970241218925891758523071361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cda822f105d8d697
  have hBridge2 : q11EdgeS005G001082P07AtanP1 = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b692c66cb6cfeae
  have hBridge3 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge10 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14981907342299867960769 : Int) * (14981907342299867960769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (224457547613258692970241218925891758523071361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P07AtanP1 * (q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (224457547613258692970241218925891758523071361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224457547613258692970241218925891758523071361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (224457547613258692970241218925891758523071361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P07AtanP1 * (q11EdgeS005G001082P07AtanDown ^ 2)) = q11EdgeS005G001082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07AtanDown ^ 2) 1 q11EdgeS005G001082P07AtanP1 q11EdgeS005G001082P07AtanP2 q11EdgeS005G001082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aababde35b0e75fe : q11EdgeS005G001082P07AtanP3 = N3.frac (3362802180621702615838179312664695600835429949918969246261735436609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanP3_exact : (q11EdgeS005G001082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G001082P07AtanP3 = N3.frac (3362802180621702615838179312664695600835429949918969246261735436609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aababde35b0e75fe
  have hBridge2 : q11EdgeS005G001082P07AtanP2 = N3.frac (224457547613258692970241218925891758523071361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cda822f105d8d697
  have hBridge3 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge10 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (224457547613258692970241218925891758523071361 : Int) * (14981907342299867960769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3362802180621702615838179312664695600835429949918969246261735436609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P07AtanP2 * (q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (3362802180621702615838179312664695600835429949918969246261735436609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3362802180621702615838179312664695600835429949918969246261735436609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3362802180621702615838179312664695600835429949918969246261735436609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P07AtanP2 * (q11EdgeS005G001082P07AtanDown ^ 2)) = q11EdgeS005G001082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07AtanDown ^ 2) 2 q11EdgeS005G001082P07AtanP2 q11EdgeS005G001082P07AtanP3 q11EdgeS005G001082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_16d892a411f8a7fe : q11EdgeS005G001082P07AtanP4 = N3.frac (50381190680558293177139200500359864438533953625700343247488449296060884265088924698392321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanP4_exact : (q11EdgeS005G001082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G001082P07AtanP4 = N3.frac (50381190680558293177139200500359864438533953625700343247488449296060884265088924698392321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16d892a411f8a7fe
  have hBridge2 : q11EdgeS005G001082P07AtanP3 = N3.frac (3362802180621702615838179312664695600835429949918969246261735436609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aababde35b0e75fe
  have hBridge3 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge10 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3362802180621702615838179312664695600835429949918969246261735436609 : Int) * (14981907342299867960769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (50381190680558293177139200500359864438533953625700343247488449296060884265088924698392321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P07AtanP3 * (q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (50381190680558293177139200500359864438533953625700343247488449296060884265088924698392321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50381190680558293177139200500359864438533953625700343247488449296060884265088924698392321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (50381190680558293177139200500359864438533953625700343247488449296060884265088924698392321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P07AtanP3 * (q11EdgeS005G001082P07AtanDown ^ 2)) = q11EdgeS005G001082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07AtanDown ^ 2) 3 q11EdgeS005G001082P07AtanP3 q11EdgeS005G001082P07AtanP4 q11EdgeS005G001082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_89b6d913c24c7056 : q11EdgeS005G001082P07AtanP5 = N3.frac (754806330570865974120063457201811504817090484541003950209173297407936994021439866130768184654074685670998854849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanP5_exact : (q11EdgeS005G001082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G001082P07AtanP5 = N3.frac (754806330570865974120063457201811504817090484541003950209173297407936994021439866130768184654074685670998854849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89b6d913c24c7056
  have hBridge2 : q11EdgeS005G001082P07AtanP4 = N3.frac (50381190680558293177139200500359864438533953625700343247488449296060884265088924698392321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16d892a411f8a7fe
  have hBridge3 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge10 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50381190680558293177139200500359864438533953625700343247488449296060884265088924698392321 : Int) * (14981907342299867960769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (754806330570865974120063457201811504817090484541003950209173297407936994021439866130768184654074685670998854849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P07AtanP4 * (q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (754806330570865974120063457201811504817090484541003950209173297407936994021439866130768184654074685670998854849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (754806330570865974120063457201811504817090484541003950209173297407936994021439866130768184654074685670998854849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (754806330570865974120063457201811504817090484541003950209173297407936994021439866130768184654074685670998854849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P07AtanP4 * (q11EdgeS005G001082P07AtanDown ^ 2)) = q11EdgeS005G001082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07AtanDown ^ 2) 4 q11EdgeS005G001082P07AtanP4 q11EdgeS005G001082P07AtanP5 q11EdgeS005G001082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9806bb2e46f50174 : q11EdgeS005G001082P07AtanP6 = N3.frac (11308438505994078224091177982259514717799219620265428725628880833699519227494265655708497915090687069290361355614612492404903857418881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanP6_exact : (q11EdgeS005G001082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G001082P07AtanP6 = N3.frac (11308438505994078224091177982259514717799219620265428725628880833699519227494265655708497915090687069290361355614612492404903857418881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9806bb2e46f50174
  have hBridge2 : q11EdgeS005G001082P07AtanP5 = N3.frac (754806330570865974120063457201811504817090484541003950209173297407936994021439866130768184654074685670998854849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89b6d913c24c7056
  have hBridge3 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122400601887 : Int) * (122400601887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14981907342299867960769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P07AtanDown ^ 2) = (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanDown) := pow_two q11EdgeS005G001082P07AtanDown
  have hBridge10 : (q11EdgeS005G001082P07AtanDown ^ 2) = N3.frac (14981907342299867960769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (754806330570865974120063457201811504817090484541003950209173297407936994021439866130768184654074685670998854849 : Int) * (14981907342299867960769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11308438505994078224091177982259514717799219620265428725628880833699519227494265655708497915090687069290361355614612492404903857418881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P07AtanP5 * (q11EdgeS005G001082P07AtanDown ^ 2)) = N3.frac (11308438505994078224091177982259514717799219620265428725628880833699519227494265655708497915090687069290361355614612492404903857418881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11308438505994078224091177982259514717799219620265428725628880833699519227494265655708497915090687069290361355614612492404903857418881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11308438505994078224091177982259514717799219620265428725628880833699519227494265655708497915090687069290361355614612492404903857418881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P07AtanP5 * (q11EdgeS005G001082P07AtanDown ^ 2)) = q11EdgeS005G001082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P07AtanDown ^ 2) 5 q11EdgeS005G001082P07AtanP5 q11EdgeS005G001082P07AtanP6 q11EdgeS005G001082P07AtanP5_exact hBridge19
def q11EdgeS005G001082P07AtanSeries : QI := ⟨((1904588169414179204091343314689958680215602452916478527173230134477005859375426064001477299598543725267235035785238727827532742604023994663586761970751571049697 : Rat) / (5005 * 2 ^ 520)), ((1904588169430869358538917423526576194942135713520212453641093643892266547243760014574158053621472697816983207333345183011794497189845336457020597918511635284767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G001082P07AtanShifted : QI := ⟨((582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961 : Rat) / (477313995361328125 * 2 ^ 520)), ((582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G001082P07AtanPositive : QI := ⟨((582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961 : Rat) / (477313995361328125 * 2 ^ 520)), ((582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G001082P07AtanValue : QI := ⟨((391255590835 : Rat) / 1099511627776), ((391255590837 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0b0f156362c0b3a3 : q11EdgeS005G001082P07AtanSeries.lo = N3.frac (1904588169414179204091343314689958680215602452916478527173230134477005859375426064001477299598543725267235035785238727827532742604023994663586761970751571049697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9dfafbd23a1e0277 : q11EdgeS005G001082P07AtanSeries.hi = N3.frac (1904588169430869358538917423526576194942135713520212453641093643892266547243760014574158053621472697816983207333345183011794497189845336457020597918511635284767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanSeries_exact : atser q11EdgeS005G001082P07AtanRatio = q11EdgeS005G001082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082P07AtanRatio q11EdgeS005G001082P07AtanDown q11EdgeS005G001082P07AtanUp q11EdgeS005G001082P07AtanH0 q11EdgeS005G001082P07AtanP6 q11EdgeS005G001082P07AtanSeries
    q11EdgeS005G001082P07AtanDown_exact q11EdgeS005G001082P07AtanUp_exact q11EdgeS005G001082P07AtanH0_exact q11EdgeS005G001082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P07AtanDown = N3.frac (122400601887) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P07AtanUp = N3.frac (3825018809) (34359738368) := by simp only [q11EdgeS005G001082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P07AtanH0 = N3.frac (990089656643099563171229454023763452168555576343176598256948178539003754860067903600265697691381643144770748650014248403357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b8bbd9eb4fee682
  have hBridge7 : q11EdgeS005G001082P07AtanP6 = N3.frac (11308438505994078224091177982259514717799219620265428725628880833699519227494265655708497915090687069290361355614612492404903857418881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9806bb2e46f50174
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (122400601887 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G001082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (122400601887 : Int) * (990089656643099563171229454023763452168555576343176598256948178539003754860067903600265697691381643144770748650014248403357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (121187569895208554477425263614291040546344137919814994092183652132942395900225312862362815650545099493542987111393336715696825551334659 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanH0) = N3.frac (121187569895208554477425263614291040546344137919814994092183652132942395900225312862362815650545099493542987111393336715696825551334659) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (122400601887 : Int) * (11308438505994078224091177982259514717799219620265428725628880833699519227494265655708497915090687069290361355614612492404903857418881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1384159679535802231886520248595406809691159433539388058715074396635019506347827395099792862227784717469508303894953815882629448258439064678028447 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanP6) = N3.frac (1384159679535802231886520248595406809691159433539388058715074396635019506347827395099792862227784717469508303894953815882629448258439064678028447) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1384159679535802231886520248595406809691159433539388058715074396635019506347827395099792862227784717469508303894953815882629448258439064678028447 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1384159679535802231886520248595406809691159433539388058715074396635019506347827395099792862227784717469508303894953815882629448258439064678028447 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanP6) / (13 : Rat)) = N3.frac (1384159679535802231886520248595406809691159433539388058715074396635019506347827395099792862227784717469508303894953815882629448258439064678028447) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((121187569895208554477425263614291040546344137919814994092183652132942395900225312862362815650545099493542987111393336715696825551334659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1384159679535802231886520248595406809691159433539388058715074396635019506347827395099792862227784717469508303894953815882629448258439064678028447 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1904588169414179204091343314689958680215602452916478527173230134477005859375426064001477299598543725267235035785238727827532742604023994663586761970751571049697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanH0) - ((q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanP6) / (13 : Rat))) = N3.frac (1904588169414179204091343314689958680215602452916478527173230134477005859375426064001477299598543725267235035785238727827532742604023994663586761970751571049697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((121187569895208554477425263614291040546344137919814994092183652132942395900225312862362815650545099493542987111393336715696825551334659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1384159679535802231886520248595406809691159433539388058715074396635019506347827395099792862227784717469508303894953815882629448258439064678028447 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1904588169415245007044585882408511300807020916159940719937055463282216466660835029021365126692770565771150430017690249221531857042253619338745760050553652953887 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanH0) + ((q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanP6) / (13 : Rat))) = N3.frac (1904588169415245007044585882408511300807020916159940719937055463282216466660835029021365126692770565771150430017690249221531857042253619338745760050553652953887) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3825018809 : Int) * 1099511627776 - (122400601887 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G001082P07AtanUp - q11EdgeS005G001082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1904588169415245007044585882408511300807020916159940719937055463282216466660835029021365126692770565771150430017690249221531857042253619338745760050553652953887 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1904588169430869358538917423526576194942135713520212453641093643892266547243760014574158053621472697816983207333345183011794497189845336457020597918511635284767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanH0) + ((q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P07AtanUp - q11EdgeS005G001082P07AtanDown)) = N3.frac (1904588169430869358538917423526576194942135713520212453641093643892266547243760014574158053621472697816983207333345183011794497189845336457020597918511635284767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G001082P07AtanSeries.lo = N3.frac (1904588169414179204091343314689958680215602452916478527173230134477005859375426064001477299598543725267235035785238727827532742604023994663586761970751571049697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b0f156362c0b3a3
  have hBridge52 : q11EdgeS005G001082P07AtanSeries.hi = N3.frac (1904588169430869358538917423526576194942135713520212453641093643892266547243760014574158053621472697816983207333345183011794497189845336457020597918511635284767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dfafbd23a1e0277
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1904588169414179204091343314689958680215602452916478527173230134477005859375426064001477299598543725267235035785238727827532742604023994663586761970751571049697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1904588169414179204091343314689958680215602452916478527173230134477005859375426064001477299598543725267235035785238727827532742604023994663586761970751571049697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanH0) - ((q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanP6) / (13 : Rat))) = q11EdgeS005G001082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1904588169430869358538917423526576194942135713520212453641093643892266547243760014574158053621472697816983207333345183011794497189845336457020597918511635284767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1904588169430869358538917423526576194942135713520212453641093643892266547243760014574158053621472697816983207333345183011794497189845336457020597918511635284767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanH0) + ((q11EdgeS005G001082P07AtanDown * q11EdgeS005G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P07AtanUp - q11EdgeS005G001082P07AtanDown)) = q11EdgeS005G001082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ccfa68b3b04bd689 : q11EdgeS005G001082P07AtanShifted.lo = N3.frac (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_789323e244dee572 : q11EdgeS005G001082P07AtanShifted.hi = N3.frac (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanShifted_exact : atanS q11EdgeS005G001082P07AtanReduced = q11EdgeS005G001082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082P07AtanReduced q11EdgeS005G001082P07AtanRatio q11EdgeS005G001082P07AtanIndex q11EdgeS005G001082P07AtanSeries q11EdgeS005G001082P07AtanShifted
    q11EdgeS005G001082P07AtanIndex_exact q11EdgeS005G001082P07AtanRatio_exact q11EdgeS005G001082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P07AtanSeries.lo = N3.frac (1904588169414179204091343314689958680215602452916478527173230134477005859375426064001477299598543725267235035785238727827532742604023994663586761970751571049697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b0f156362c0b3a3
  have hBridge9 : q11EdgeS005G001082P07AtanSeries.hi = N3.frac (1904588169430869358538917423526576194942135713520212453641093643892266547243760014574158053621472697816983207333345183011794497189845336457020597918511635284767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dfafbd23a1e0277
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1904588169414179204091343314689958680215602452916478527173230134477005859375426064001477299598543725267235035785238727827532742604023994663586761970751571049697 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G001082P07AtanSeries.lo) = N3.frac (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1904588169430869358538917423526576194942135713520212453641093643892266547243760014574158053621472697816983207333345183011794497189845336457020597918511635284767 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G001082P07AtanSeries.hi) = N3.frac (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082P07AtanShifted.lo = N3.frac (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccfa68b3b04bd689
  have hBridge21 : q11EdgeS005G001082P07AtanShifted.hi = N3.frac (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_789323e244dee572
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G001082P07AtanSeries.lo) = q11EdgeS005G001082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G001082P07AtanSeries.hi) = q11EdgeS005G001082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_40325f245998ebe2 : q11EdgeS005G001082P07AtanPositive.lo = N3.frac (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8466d69facc11bcf : q11EdgeS005G001082P07AtanPositive.hi = N3.frac (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P07AtanPositive_exact : atanP q11EdgeS005G001082P07AtanMagnitude = q11EdgeS005G001082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082P07AtanMagnitude q11EdgeS005G001082P07AtanReduced q11EdgeS005G001082P07AtanShifted q11EdgeS005G001082P07AtanPositive
    q11EdgeS005G001082P07AtanReduced_exact q11EdgeS005G001082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P07AtanMagnitude = N3.frac (384491308170525666827) (1034506430856250000000) := by simp only [q11EdgeS005G001082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1034506430856250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (384491308170525666827 : Int) * 1 ≤ (1 : Int) * 1034506430856250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G001082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P07AtanShifted.lo = N3.frac (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccfa68b3b04bd689
  have hBridge10 : q11EdgeS005G001082P07AtanShifted.hi = N3.frac (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_789323e244dee572
  have hBridge11 : q11EdgeS005G001082P07AtanPositive.lo = N3.frac (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40325f245998ebe2
  have hBridge12 : q11EdgeS005G001082P07AtanPositive.hi = N3.frac (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8466d69facc11bcf
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G001082P07AtanShifted.lo = q11EdgeS005G001082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G001082P07AtanShifted.hi = q11EdgeS005G001082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G001082P07AtanValue_exact : atanI q11EdgeS005G001082P07AtanArgument = q11EdgeS005G001082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082P07AtanArgument q11EdgeS005G001082P07AtanMagnitude q11EdgeS005G001082P07AtanPositive q11EdgeS005G001082P07AtanValue
    q11EdgeS005G001082P07AtanMagnitude_exact q11EdgeS005G001082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P07AtanArgument = N3.frac (384491308170525666827) (1034506430856250000000) := by simp only [q11EdgeS005G001082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1034506430856250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1034506430856250000000 ≤ (384491308170525666827 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P07AtanPositive.lo = N3.frac (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40325f245998ebe2
  have hBridge10 : q11EdgeS005G001082P07AtanPositive.hi = N3.frac (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8466d69facc11bcf
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (391255590835 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 772778548066725224636356565765878678635569388222052696023820520060290427303737551963294337863495831691550324513928055980789431147031713700710828314200832057341681960784756736 rfl
  have hInt13 : (582992064984872061162966359383319632524050670501855169926774412504319501262777814701202575637677489652451870081535205495485285794138907372288302854244042787625553784944114961 : Int) * 1099511627776 < ((391255590835 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 865553451185293781305244877496334697048859955822501231112566809671824537796802062755782343345619198962468460891915759559323805754183925522480099744281855942658318039215243263 rfl
  have hBridge14 : (rdn q11EdgeS005G001082P07AtanPositive.lo) = N3.frac (391255590835) 1099511627776 := root129_rdn_cert (391255590835 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((391255590837 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 884536091419383260111451498047278566988164884756996946085247134337874580320686904880622175238342455392254772642986263334219656299649050210605446981952195014178505175976640511 rfl
  have hInt17 : (582992064986463758329593520516663445118466113359896580327193364787461393833497842642515784947811828135367899301126063500238696383770531926723044017278352750599332796822799087 : Int) * 1099511627776 ≤ (391255590837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 753795907832635745830149945214934808696264459287556981051140195394240384779852709838454505970772575261764012762857552205893580601566589012585481076530492985821494824023359488 rfl
  have hBridge18 : (rup q11EdgeS005G001082P07AtanPositive.hi) = N3.frac (391255590837) 1099511627776 := root129_rup_cert (391255590837 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082P07AtanValue.lo = N3.frac (391255590835) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082P07AtanValue.hi = N3.frac (391255590837) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (391255590835 : Int) * 1099511627776 = (391255590835 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082P07AtanPositive.lo) = q11EdgeS005G001082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (391255590837 : Int) * 1099511627776 = (391255590837 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082P07AtanPositive.hi) = q11EdgeS005G001082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082P07 : EV := ⟨⟨((5872472765 : Rat) / 137438953472), ((46979782695 : Rat) / 1099511627776)⟩, ⟨((326138140083 : Rat) / 2199023255552), ((163069071455 : Rat) / 1099511627776)⟩, ⟨((391255590835 : Rat) / 1099511627776), ((391255590837 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082P07AtU_exact : edge q11EdgeS005G001082P07U q11EdgeS005G001082Y = q11EdgeS005G001082P07 := by
  refine q11Edge082_exact q11EdgeS005G001082P07U q11EdgeS005G001082Y q11EdgeS005G001082P07LogArgument q11EdgeS005G001082P07AtanArgument q11EdgeS005G001082P07LogValue q11EdgeS005G001082P07AtanValue q11EdgeS005G001082P07
    q11EdgeS005G001082P07LogArgument_exact q11EdgeS005G001082P07AtanArgument_exact q11EdgeS005G001082P07LogValue_exact q11EdgeS005G001082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P07U = N3.frac (384491308170525666827) (951524225085848755625) := by simp only [q11EdgeS005G001082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (951524225085848755625 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 951524225085848755625 ≤ (384491308170525666827 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082P07LogValue.lo = N3.frac (326138140083) (1099511627776) := by simp only [q11EdgeS005G001082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082P07LogValue.hi = N3.frac (163069071455) (549755813888) := by simp only [q11EdgeS005G001082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (326138140083 : Int) * (2199023255552 : Int) = (326138140083 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.lo) = N3.frac (326138140083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (163069071455 : Int) * (1099511627776 : Int) = (163069071455 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.hi) = N3.frac (163069071455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082P07AtanValue.lo = N3.frac (391255590835) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082P07AtanValue.hi = N3.frac (391255590837) (1099511627776) := by simp only [q11EdgeS005G001082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((326138140083 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1872885115469 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1872885115469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (951524225085848755625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2092423899184877157279575572480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (384491308170525666827 : Int) * (-1872885115469 : Int) * (2092423899184877157279575572480000 : Int) = (-720108048099781826657714117846863 : Int) * 951524225085848755625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.lo) - (1 : Rat))) = N3.frac (-720108048099781826657714117846863) (2092423899184877157279575572480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (21195541928534006860611584 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (391255590835 : Int) * (21195541928534006860611584 : Int) = (8200089643988435346484375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082P07AtanValue.lo) = N3.frac (8200089643988435346484375) (21195541928534006860611584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2092423899184877157279575572480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (21195541928534006860611584 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2092423899184877157279575572480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-720108048099781826657714117846863 : Int) * 21195541928534006860611584 + (8200089643988435346484375 : Int) * 2092423899184877157279575572480000) * (2092423899184877157279575572480000 : Int) = (89404801554756510747223382153137 : Int) * 2092423899184877157279575572480000 * 21195541928534006860611584 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P07AtanValue.lo)) = N3.frac (89404801554756510747223382153137) (2092423899184877157279575572480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((163069071455 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-936442556321 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.hi) - (1 : Rat)) = N3.frac (-936442556321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (951524225085848755625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1046211949592438578639787786240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (384491308170525666827 : Int) * (-936442556321 : Int) * (1046211949592438578639787786240000 : Int) = (-360054023506412449229819028863467 : Int) * 951524225085848755625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.hi) - (1 : Rat))) = N3.frac (-360054023506412449229819028863467) (1046211949592438578639787786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (391255590837 : Int) * (13077649369905482232997347328 : Int) = (5059455310366727269552265625 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082P07AtanValue.hi) = N3.frac (5059455310366727269552265625) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1046211949592438578639787786240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1046211949592438578639787786240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-360054023506412449229819028863467 : Int) * 13077649369905482232997347328 + (5059455310366727269552265625 : Int) * 1046211949592438578639787786240000) * (1046211949592438578639787786240000 : Int) = (44702401322925732334362221136533 : Int) * 1046211949592438578639787786240000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P07AtanValue.hi)) = N3.frac (44702401322925732334362221136533) (1046211949592438578639787786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2092423899184877157279575572480000 : Nat) := by decide +kernel
  have hInt79 : (46979782120 : Int) * 2092423899184877157279575572480000 ≤ (89404801554756510747223382153137 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (89404801554756510747223382153137 : Int) * 1099511627776 < ((46979782120 : Int)+1) * 2092423899184877157279575572480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P07AtanValue.lo))) = N3.frac (46979782120) 1099511627776 := root129_rdn_cert (46979782120 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1046211949592438578639787786240000 : Nat) := by decide +kernel
  have hInt83 : ((46979782695 : Int)-1) * 1046211949592438578639787786240000 < (44702401322925732334362221136533 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (44702401322925732334362221136533 : Int) * 1099511627776 ≤ (46979782695 : Int) * 1046211949592438578639787786240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P07AtanValue.hi))) = N3.frac (46979782695) 1099511627776 := root129_rup_cert (46979782695 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082P07.g.lo = N3.frac (5872472765) (137438953472) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (46979782120 : Int) * 137438953472 = (5872472765 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P07AtanValue.lo))) = q11EdgeS005G001082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082P07.g.hi = N3.frac (46979782695) (1099511627776) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (46979782695 : Int) * 1099511627776 = (46979782695 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P07AtanValue.hi))) = q11EdgeS005G001082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082P07.l.lo = N3.frac (326138140083) (2199023255552) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (326138140083 : Int) * 2199023255552 = (326138140083 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.lo) = q11EdgeS005G001082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082P07.l.hi = N3.frac (163069071455) (1099511627776) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (163069071455 : Int) * 1099511627776 = (163069071455 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P07LogValue.hi) = q11EdgeS005G001082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082P07.a.lo = N3.frac (391255590835) (1099511627776) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (391255590835 : Int) * 1099511627776 = (391255590835 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082P07AtanValue.lo = q11EdgeS005G001082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082P07.a.hi = N3.frac (391255590837) (1099511627776) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (391255590837 : Int) * 1099511627776 = (391255590837 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082P07AtanValue.hi = q11EdgeS005G001082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082P07_exact : edge (q11EdgeS005G001082X - pinnedEdge 7) q11EdgeS005G001082Y = q11EdgeS005G001082P07 := by
  rw [q11EdgeS005G001082P07U_exact]
  exact q11EdgeS005G001082P07AtU_exact

end Li2Lean.P0.Q11Data
end
