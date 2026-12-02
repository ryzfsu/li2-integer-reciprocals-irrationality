/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G019.Coordinates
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

def q11EdgeS005G019082P02U : Rat := ((-18745689520461813371 : Rat) / 336019785482100605000)
def q11EdgeS005G019082P02LogArgument : Rat := ((106009685605807222372452176915429634383641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082P02AtanArgument : Rat := ((-18745689520461813371 : Rat) / 325051203243750000000)
theorem q11EdgeS005G019082P02U_exact : q11EdgeS005G019082X - pinnedEdge 2 = q11EdgeS005G019082P02U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 32 - (16 : Int) * 336019785482100605000) * (336019785482100605000 : Int) = (-18745689520461813371 : Int) * 336019785482100605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X - pinnedEdge 2) = N3.frac (-18745689520461813371) (336019785482100605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082P02U = N3.frac (-18745689520461813371) (336019785482100605000) := by simp only [q11EdgeS005G019082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-18745689520461813371 : Int) * 336019785482100605000 = (-18745689520461813371 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X - pinnedEdge 2) = q11EdgeS005G019082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082P02LogArgument_exact : q11EdgeS005G019082P02U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082P02LogArgument := by
  have hBridge1 : q11EdgeS005G019082P02U = N3.frac (-18745689520461813371) (336019785482100605000) := by simp only [q11EdgeS005G019082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-18745689520461813371 : Int) * (-18745689520461813371 : Int) * (112909296235436908513360843341366025000000 : Int) = (351400875597551850538114415429634383641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P02U * q11EdgeS005G019082P02U) = N3.frac (351400875597551850538114415429634383641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02U ^ 2) = (q11EdgeS005G019082P02U * q11EdgeS005G019082P02U) := pow_two q11EdgeS005G019082P02U
  have hBridge8 : (q11EdgeS005G019082P02U ^ 2) = N3.frac (351400875597551850538114415429634383641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65010240648750000 : Int) * (65010240648750000 : Int) * (4516371849417476340534433733654641 : Int) = (4226331389208386820876562500000000 : Int) * 67203957096420121 * 67203957096420121 := by decide +kernel
  have hBridge14 : (q11EdgeS005G019082Y * q11EdgeS005G019082Y) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G019082Y ^ 2) = (q11EdgeS005G019082Y * q11EdgeS005G019082Y) := pow_two q11EdgeS005G019082Y
  have hBridge16 : (q11EdgeS005G019082Y ^ 2) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := hBridge15.trans hBridge14
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((351400875597551850538114415429634383641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (106009685605807222372452176915429634383641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082P02U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (106009685605807222372452176915429634383641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082P02LogArgument = N3.frac (106009685605807222372452176915429634383641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (106009685605807222372452176915429634383641 : Int) * 112909296235436908513360843341366025000000 = (106009685605807222372452176915429634383641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082P02U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082P02AtanArgument_exact : q11EdgeS005G019082P02U / q11EdgeS005G019082Y = q11EdgeS005G019082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G019082P02U = N3.frac (-18745689520461813371) (336019785482100605000) := by simp only [q11EdgeS005G019082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-18745689520461813371 : Int) * 67203957096420121 * (325051203243750000000 : Int) = (-18745689520461813371 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P02U / q11EdgeS005G019082Y) = N3.frac (-18745689520461813371) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082P02AtanArgument = N3.frac (-18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-18745689520461813371 : Int) * 325051203243750000000 = (-18745689520461813371 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P02U / q11EdgeS005G019082Y) = q11EdgeS005G019082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082P02LogK : Int := 0
def q11EdgeS005G019082P02LogDown : Rat := ((258080791101 : Rat) / 274877906944)
def q11EdgeS005G019082P02LogUp : Rat := ((1032323164405 : Rat) / 1099511627776)
def q11EdgeS005G019082P02LogY : Rat := ((-16797115843 : Rat) / 532958698045)
theorem q11EdgeS005G019082P02LogK_exact : logRed q11EdgeS005G019082P02LogArgument = q11EdgeS005G019082P02LogK := by
  have hBridge1 : q11EdgeS005G019082P02LogArgument = N3.frac (106009685605807222372452176915429634383641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-31494967452544856332842479176939463518039 : Int) * 106009685605807222372452176915429634383641 + (29570387108316138070921815944729732199650 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082P02LogArgument.num = (106009685605807222372452176915429634383641 : Int) ∧ q11EdgeS005G019082P02LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (-31494967452544856332842479176939463518039) (29570387108316138070921815944729732199650) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 106009685605807222372452176915429634383641 := by decide +kernel
  have hInt6 : (106009685605807222372452176915429634383641 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 106009685605807222372452176915429634383641 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 112909296235436908513360843341366025000000 := by decide +kernel
  have hInt9 : (112909296235436908513360843341366025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 112909296235436908513360843341366025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (106009685605807222372452176915429634383641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (106009685605807222372452176915429634383641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P02LogArgument / pow2z (0 : Int)) = N3.frac (106009685605807222372452176915429634383641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (106009685605807222372452176915429634383641 : Int) * 3 ≤ (4 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082P02LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 112909296235436908513360843341366025000000 ≤ (106009685605807222372452176915429634383641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082P02LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 106009685605807222372452176915429634383641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082P02LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G019082P02LogDown_exact : rdn (q11EdgeS005G019082P02LogArgument / pow2z q11EdgeS005G019082P02LogK) = q11EdgeS005G019082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P02LogArgument = N3.frac (106009685605807222372452176915429634383641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (106009685605807222372452176915429634383641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (106009685605807222372452176915429634383641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P02LogArgument / pow2z q11EdgeS005G019082P02LogK) = N3.frac (106009685605807222372452176915429634383641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112909296235436908513360843341366025000000 : Nat) := by decide +kernel
  have hInt17 : (1032323164404 : Int) * 112909296235436908513360843341366025000000 ≤ (106009685605807222372452176915429634383641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (106009685605807222372452176915429634383641 : Int) * 1099511627776 < ((1032323164404 : Int)+1) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082P02LogArgument / pow2z q11EdgeS005G019082P02LogK)) = N3.frac (1032323164404) 1099511627776 := root129_rdn_cert (1032323164404 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P02LogDown = N3.frac (258080791101) (274877906944) := by simp only [q11EdgeS005G019082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1032323164404 : Int) * 274877906944 = (258080791101 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082P02LogArgument / pow2z q11EdgeS005G019082P02LogK)) = q11EdgeS005G019082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P02LogUp_exact : rup (q11EdgeS005G019082P02LogArgument / pow2z q11EdgeS005G019082P02LogK) = q11EdgeS005G019082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P02LogArgument = N3.frac (106009685605807222372452176915429634383641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (106009685605807222372452176915429634383641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (106009685605807222372452176915429634383641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P02LogArgument / pow2z q11EdgeS005G019082P02LogK) = N3.frac (106009685605807222372452176915429634383641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112909296235436908513360843341366025000000 : Nat) := by decide +kernel
  have hInt17 : ((1032323164405 : Int)-1) * 112909296235436908513360843341366025000000 < (106009685605807222372452176915429634383641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (106009685605807222372452176915429634383641 : Int) * 1099511627776 ≤ (1032323164405 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082P02LogArgument / pow2z q11EdgeS005G019082P02LogK)) = N3.frac (1032323164405) 1099511627776 := root129_rup_cert (1032323164405 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P02LogUp = N3.frac (1032323164405) (1099511627776) := by simp only [q11EdgeS005G019082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1032323164405 : Int) * 1099511627776 = (1032323164405 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082P02LogArgument / pow2z q11EdgeS005G019082P02LogK)) = q11EdgeS005G019082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P02LogY_exact : logCoordinate q11EdgeS005G019082P02LogDown = q11EdgeS005G019082P02LogY := by
  have hBridge1 : q11EdgeS005G019082P02LogDown = N3.frac (258080791101) (274877906944) := by simp only [q11EdgeS005G019082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((258080791101 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-16797115843 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082P02LogDown - (1 : Rat)) = N3.frac (-16797115843) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((258080791101 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (532958698045 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P02LogDown + (1 : Rat)) = N3.frac (532958698045) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-16797115843 : Int) * 274877906944 * (532958698045 : Int) = (-16797115843 : Int) * 274877906944 * (532958698045 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082P02LogDown - (1 : Rat)) / (q11EdgeS005G019082P02LogDown + (1 : Rat))) = N3.frac (-16797115843) (532958698045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082P02LogDown = ((q11EdgeS005G019082P02LogDown - (1 : Rat)) / (q11EdgeS005G019082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082P02LogDown = N3.frac (-16797115843) (532958698045) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-16797115843 : Int) * 532958698045 = (-16797115843 : Int) * 532958698045 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082P02LogDown = q11EdgeS005G019082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082P02LogH0 : Rat := ((1281777477680742530220771958821898257571615965512459798761679292732216214408220400492040111442489611487959707876300155612 : Rat) / 1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125)
def q11EdgeS005G019082P02LogH1 : Rat := ((1504594097538234856881858552049921028398210837390590382633796797827802929296288559186254877223463 : Rat) / 4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125)
def q11EdgeS005G019082P02LogH2 : Rat := ((3178577602678476992376584181979023588891007071946618121126993672402623712 : Rat) / 15881611248728177148568960403266487470082331567209506231447790379247078125)
def q11EdgeS005G019082P02LogH3 : Rat := ((7993649065670415242085075773046268762602626952863 : Rat) / 55912312177333402845807833893668570838679394733125)
def q11EdgeS005G019082P02LogH4 : Rat := ((3127033999945824809448116 : Rat) / 28120452408360327195380475)
def q11EdgeS005G019082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P02LogP1 : Rat := ((282143100643161600649 : Rat) / 284044973821821486822025)
def q11EdgeS005G019082P02LogP2 : Rat := ((79604729240537216029798588349383757221201 : Rat) / 80681547153439253745754450063013810734025100625)
def q11EdgeS005G019082P02LogP3 : Rat := ((22459925133784520873591236090898577315907336010249247518159449 : Rat) / 22917187949102708728093737955651497070825875277358594850574012091265625)
def q11EdgeS005G019082P02LogP4 : Rat := ((6336912917459240850791297395636497586660561741889198825554196738379121913243882401 : Rat) / 6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625)
def q11EdgeS005G019082P02LogP5 : Rat := ((1787916259037653392455303864038147313459884353598850893713168995623822530635931176178629816934281278249 : Rat) / 1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625)
def q11EdgeS005G019082P02LogP6 : Rat := ((504448237015205627861885311894119614660692992087194310701071655696837664959123968513400105445919388324225624859020587983601 : Rat) / 525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625)
theorem q11EdgeS005G019082P02LogH6_exact : hsum (q11EdgeS005G019082P02LogY ^ 2) 6 0 = q11EdgeS005G019082P02LogH6 := by
  have hBridge1 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge8 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082P02LogH5_exact : hsum (q11EdgeS005G019082P02LogY ^ 2) 5 1 = q11EdgeS005G019082P02LogH5 := by
  have hBridge1 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge8 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (282143100643161600649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 284044973821821486822025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH6)) = q11EdgeS005G019082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 5 0 q11EdgeS005G019082P02LogH6 q11EdgeS005G019082P02LogH5 q11EdgeS005G019082P02LogH6_exact hBridge32
theorem q11EdgeS005G019082P02LogH4_exact : hsum (q11EdgeS005G019082P02LogY ^ 2) 4 2 = q11EdgeS005G019082P02LogH4 := by
  have hBridge1 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge8 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P02LogH4 = N3.frac (3127033999945824809448116) (28120452408360327195380475) := by simp only [q11EdgeS005G019082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3124494712040036355042275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (282143100643161600649 : Int) * (1 : Int) * (3124494712040036355042275 : Int) = (282143100643161600649 : Int) * 284044973821821486822025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH5) = N3.frac (282143100643161600649) (3124494712040036355042275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3124494712040036355042275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28120452408360327195380475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3124494712040036355042275 + (282143100643161600649 : Int) * 9) * (28120452408360327195380475 : Int) = (3127033999945824809448116 : Int) * 9 * 3124494712040036355042275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH5)) = N3.frac (3127033999945824809448116) (28120452408360327195380475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28120452408360327195380475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28120452408360327195380475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3127033999945824809448116 : Int) * 28120452408360327195380475 = (3127033999945824809448116 : Int) * 28120452408360327195380475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH5)) = q11EdgeS005G019082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 4 1 q11EdgeS005G019082P02LogH5 q11EdgeS005G019082P02LogH4 q11EdgeS005G019082P02LogH5_exact hBridge32
theorem q11EdgeS005G019082P02LogH3_exact : hsum (q11EdgeS005G019082P02LogY ^ 2) 3 3 = q11EdgeS005G019082P02LogH3 := by
  have hBridge1 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge8 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P02LogH3 = N3.frac (7993649065670415242085075773046268762602626952863) (55912312177333402845807833893668570838679394733125) := by simp only [q11EdgeS005G019082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P02LogH4 = N3.frac (3127033999945824809448116) (28120452408360327195380475) := by simp only [q11EdgeS005G019082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28120452408360327195380475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7987473168190486120829690556238367262668484961875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (282143100643161600649 : Int) * (3127033999945824809448116 : Int) * (7987473168190486120829690556238367262668484961875 : Int) = (882271068561303036483602401128785704877427284 : Int) * 284044973821821486822025 * 28120452408360327195380475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH4) = N3.frac (882271068561303036483602401128785704877427284) (7987473168190486120829690556238367262668484961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7987473168190486120829690556238367262668484961875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (55912312177333402845807833893668570838679394733125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7987473168190486120829690556238367262668484961875 + (882271068561303036483602401128785704877427284 : Int) * 7) * (55912312177333402845807833893668570838679394733125 : Int) = (7993649065670415242085075773046268762602626952863 : Int) * 7 * 7987473168190486120829690556238367262668484961875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH4)) = N3.frac (7993649065670415242085075773046268762602626952863) (55912312177333402845807833893668570838679394733125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55912312177333402845807833893668570838679394733125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55912312177333402845807833893668570838679394733125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7993649065670415242085075773046268762602626952863 : Int) * 55912312177333402845807833893668570838679394733125 = (7993649065670415242085075773046268762602626952863 : Int) * 55912312177333402845807833893668570838679394733125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH4)) = q11EdgeS005G019082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 3 2 q11EdgeS005G019082P02LogH4 q11EdgeS005G019082P02LogH3 q11EdgeS005G019082P02LogH4_exact hBridge32
theorem q11EdgeS005G019082P02LogH2_exact : hsum (q11EdgeS005G019082P02LogY ^ 2) 2 4 = q11EdgeS005G019082P02LogH2 := by
  have hBridge1 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge8 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P02LogH2 = N3.frac (3178577602678476992376584181979023588891007071946618121126993672402623712) (15881611248728177148568960403266487470082331567209506231447790379247078125) := by simp only [q11EdgeS005G019082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P02LogH3 = N3.frac (7993649065670415242085075773046268762602626952863) (55912312177333402845807833893668570838679394733125) := by simp only [q11EdgeS005G019082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (55912312177333402845807833893668570838679394733125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15881611248728177148568960403266487470082331567209506231447790379247078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (282143100643161600649 : Int) * (7993649065670415242085075773046268762602626952863 : Int) * (15881611248728177148568960403266487470082331567209506231447790379247078125 : Int) = (2255352932841562662792101325726094874540758504716874837435596553208087 : Int) * 284044973821821486822025 * 55912312177333402845807833893668570838679394733125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH3) = N3.frac (2255352932841562662792101325726094874540758504716874837435596553208087) (15881611248728177148568960403266487470082331567209506231447790379247078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15881611248728177148568960403266487470082331567209506231447790379247078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15881611248728177148568960403266487470082331567209506231447790379247078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15881611248728177148568960403266487470082331567209506231447790379247078125 + (2255352932841562662792101325726094874540758504716874837435596553208087 : Int) * 5) * (15881611248728177148568960403266487470082331567209506231447790379247078125 : Int) = (3178577602678476992376584181979023588891007071946618121126993672402623712 : Int) * 5 * 15881611248728177148568960403266487470082331567209506231447790379247078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH3)) = N3.frac (3178577602678476992376584181979023588891007071946618121126993672402623712) (15881611248728177148568960403266487470082331567209506231447790379247078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15881611248728177148568960403266487470082331567209506231447790379247078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15881611248728177148568960403266487470082331567209506231447790379247078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3178577602678476992376584181979023588891007071946618121126993672402623712 : Int) * 15881611248728177148568960403266487470082331567209506231447790379247078125 = (3178577602678476992376584181979023588891007071946618121126993672402623712 : Int) * 15881611248728177148568960403266487470082331567209506231447790379247078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH3)) = q11EdgeS005G019082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 2 3 q11EdgeS005G019082P02LogH3 q11EdgeS005G019082P02LogH2 q11EdgeS005G019082P02LogH3_exact hBridge32
theorem q11EdgeS005G019082P02LogH1_exact : hsum (q11EdgeS005G019082P02LogY ^ 2) 1 5 = q11EdgeS005G019082P02LogH1 := by
  have hBridge1 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge8 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P02LogH1 = N3.frac (1504594097538234856881858552049921028398210837390590382633796797827802929296288559186254877223463) (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125) := by simp only [q11EdgeS005G019082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P02LogH2 = N3.frac (3178577602678476992376584181979023588891007071946618121126993672402623712) (15881611248728177148568960403266487470082331567209506231447790379247078125) := by simp only [q11EdgeS005G019082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15881611248728177148568960403266487470082331567209506231447790379247078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (282143100643161600649 : Int) * (3178577602678476992376584181979023588891007071946618121126993672402623712 : Int) * (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 : Int) = (896813740454612860633556240632969103411557409374210514405711103478446916380953404197161989088 : Int) * 284044973821821486822025 * 15881611248728177148568960403266487470082331567209506231447790379247078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH2) = N3.frac (896813740454612860633556240632969103411557409374210514405711103478446916380953404197161989088) (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 + (896813740454612860633556240632969103411557409374210514405711103478446916380953404197161989088 : Int) * 3) * (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 : Int) = (1504594097538234856881858552049921028398210837390590382633796797827802929296288559186254877223463 : Int) * 3 * 4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH2)) = N3.frac (1504594097538234856881858552049921028398210837390590382633796797827802929296288559186254877223463) (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1504594097538234856881858552049921028398210837390590382633796797827802929296288559186254877223463 : Int) * 4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 = (1504594097538234856881858552049921028398210837390590382633796797827802929296288559186254877223463 : Int) * 4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH2)) = q11EdgeS005G019082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 1 4 q11EdgeS005G019082P02LogH2 q11EdgeS005G019082P02LogH1 q11EdgeS005G019082P02LogH2_exact hBridge32
theorem q11EdgeS005G019082P02LogH0_exact : hsum (q11EdgeS005G019082P02LogY ^ 2) 0 6 = q11EdgeS005G019082P02LogH0 := by
  have hBridge1 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge8 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P02LogH0 = N3.frac (1281777477680742530220771958821898257571615965512459798761679292732216214408220400492040111442489611487959707876300155612) (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125) := by simp only [q11EdgeS005G019082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P02LogH1 = N3.frac (1504594097538234856881858552049921028398210837390590382633796797827802929296288559186254877223463) (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125) := by simp only [q11EdgeS005G019082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (282143100643161600649 : Int) * (1504594097538234856881858552049921028398210837390590382633796797827802929296288559186254877223463 : Int) * (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 : Int) = (424510843888837099148432666667097653133895928893614548130396362215067705555876050864475353351164903310025435938827487 : Int) * 284044973821821486822025 * 4511091851393340732063674987427864177884397839943648516358173260172973447139722817346173145703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH1) = N3.frac (424510843888837099148432666667097653133895928893614548130396362215067705555876050864475353351164903310025435938827487) (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 + (424510843888837099148432666667097653133895928893614548130396362215067705555876050864475353351164903310025435938827487 : Int) * 1) * (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 : Int) = (1281777477680742530220771958821898257571615965512459798761679292732216214408220400492040111442489611487959707876300155612 : Int) * 1 * 1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH1)) = N3.frac (1281777477680742530220771958821898257571615965512459798761679292732216214408220400492040111442489611487959707876300155612) (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1281777477680742530220771958821898257571615965512459798761679292732216214408220400492040111442489611487959707876300155612 : Int) * 1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 = (1281777477680742530220771958821898257571615965512459798761679292732216214408220400492040111442489611487959707876300155612 : Int) * 1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P02LogY ^ 2) * q11EdgeS005G019082P02LogH1)) = q11EdgeS005G019082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 0 5 q11EdgeS005G019082P02LogH1 q11EdgeS005G019082P02LogH0 q11EdgeS005G019082P02LogH1_exact hBridge32
theorem q11EdgeS005G019082P02LogP0_exact : (q11EdgeS005G019082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P02LogP0 := by
  have hBridge1 : q11EdgeS005G019082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082P02LogP1_exact : (q11EdgeS005G019082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P02LogP1 := by
  have hBridge1 : q11EdgeS005G019082P02LogP1 = N3.frac (282143100643161600649) (284044973821821486822025) := by simp only [q11EdgeS005G019082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge10 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (282143100643161600649 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 1 * 284044973821821486822025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P02LogP0 * (q11EdgeS005G019082P02LogY ^ 2)) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (282143100643161600649 : Int) * 284044973821821486822025 = (282143100643161600649 : Int) * 284044973821821486822025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P02LogP0 * (q11EdgeS005G019082P02LogY ^ 2)) = q11EdgeS005G019082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 0 q11EdgeS005G019082P02LogP0 q11EdgeS005G019082P02LogP1 q11EdgeS005G019082P02LogP0_exact hBridge19
theorem q11EdgeS005G019082P02LogP2_exact : (q11EdgeS005G019082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P02LogP2 := by
  have hBridge1 : q11EdgeS005G019082P02LogP2 = N3.frac (79604729240537216029798588349383757221201) (80681547153439253745754450063013810734025100625) := by simp only [q11EdgeS005G019082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P02LogP1 = N3.frac (282143100643161600649) (284044973821821486822025) := by simp only [q11EdgeS005G019082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge10 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge9.trans hBridge8
  have hInt11 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80681547153439253745754450063013810734025100625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (282143100643161600649 : Int) * (282143100643161600649 : Int) * (80681547153439253745754450063013810734025100625 : Int) = (79604729240537216029798588349383757221201 : Int) * 284044973821821486822025 * 284044973821821486822025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P02LogP1 * (q11EdgeS005G019082P02LogY ^ 2)) = N3.frac (79604729240537216029798588349383757221201) (80681547153439253745754450063013810734025100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80681547153439253745754450063013810734025100625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (80681547153439253745754450063013810734025100625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (79604729240537216029798588349383757221201 : Int) * 80681547153439253745754450063013810734025100625 = (79604729240537216029798588349383757221201 : Int) * 80681547153439253745754450063013810734025100625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P02LogP1 * (q11EdgeS005G019082P02LogY ^ 2)) = q11EdgeS005G019082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 1 q11EdgeS005G019082P02LogP1 q11EdgeS005G019082P02LogP2 q11EdgeS005G019082P02LogP1_exact hBridge19
theorem q11EdgeS005G019082P02LogP3_exact : (q11EdgeS005G019082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P02LogP3 := by
  have hBridge1 : q11EdgeS005G019082P02LogP3 = N3.frac (22459925133784520873591236090898577315907336010249247518159449) (22917187949102708728093737955651497070825875277358594850574012091265625) := by simp only [q11EdgeS005G019082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P02LogP2 = N3.frac (79604729240537216029798588349383757221201) (80681547153439253745754450063013810734025100625) := by simp only [q11EdgeS005G019082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge10 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge9.trans hBridge8
  have hInt11 : (80681547153439253745754450063013810734025100625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22917187949102708728093737955651497070825875277358594850574012091265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (79604729240537216029798588349383757221201 : Int) * (282143100643161600649 : Int) * (22917187949102708728093737955651497070825875277358594850574012091265625 : Int) = (22459925133784520873591236090898577315907336010249247518159449 : Int) * 80681547153439253745754450063013810734025100625 * 284044973821821486822025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P02LogP2 * (q11EdgeS005G019082P02LogY ^ 2)) = N3.frac (22459925133784520873591236090898577315907336010249247518159449) (22917187949102708728093737955651497070825875277358594850574012091265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22917187949102708728093737955651497070825875277358594850574012091265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22917187949102708728093737955651497070825875277358594850574012091265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22459925133784520873591236090898577315907336010249247518159449 : Int) * 22917187949102708728093737955651497070825875277358594850574012091265625 = (22459925133784520873591236090898577315907336010249247518159449 : Int) * 22917187949102708728093737955651497070825875277358594850574012091265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P02LogP2 * (q11EdgeS005G019082P02LogY ^ 2)) = q11EdgeS005G019082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 2 q11EdgeS005G019082P02LogP2 q11EdgeS005G019082P02LogP3 q11EdgeS005G019082P02LogP2_exact hBridge19
theorem q11EdgeS005G019082P02LogP4_exact : (q11EdgeS005G019082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P02LogP4 := by
  have hBridge1 : q11EdgeS005G019082P02LogP4 = N3.frac (6336912917459240850791297395636497586660561741889198825554196738379121913243882401) (6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625) := by simp only [q11EdgeS005G019082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P02LogP3 = N3.frac (22459925133784520873591236090898577315907336010249247518159449) (22917187949102708728093737955651497070825875277358594850574012091265625) := by simp only [q11EdgeS005G019082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge10 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge9.trans hBridge8
  have hInt11 : (22917187949102708728093737955651497070825875277358594850574012091265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22459925133784520873591236090898577315907336010249247518159449 : Int) * (282143100643161600649 : Int) * (6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625 : Int) = (6336912917459240850791297395636497586660561741889198825554196738379121913243882401 : Int) * 22917187949102708728093737955651497070825875277358594850574012091265625 * 284044973821821486822025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P02LogP3 * (q11EdgeS005G019082P02LogY ^ 2)) = N3.frac (6336912917459240850791297395636497586660561741889198825554196738379121913243882401) (6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6336912917459240850791297395636497586660561741889198825554196738379121913243882401 : Int) * 6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625 = (6336912917459240850791297395636497586660561741889198825554196738379121913243882401 : Int) * 6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P02LogP3 * (q11EdgeS005G019082P02LogY ^ 2)) = q11EdgeS005G019082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 3 q11EdgeS005G019082P02LogP3 q11EdgeS005G019082P02LogP4 q11EdgeS005G019082P02LogP3_exact hBridge19
theorem q11EdgeS005G019082P02LogP5_exact : (q11EdgeS005G019082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P02LogP5 := by
  have hBridge1 : q11EdgeS005G019082P02LogP5 = N3.frac (1787916259037653392455303864038147313459884353598850893713168995623822530635931176178629816934281278249) (1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625) := by simp only [q11EdgeS005G019082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P02LogP4 = N3.frac (6336912917459240850791297395636497586660561741889198825554196738379121913243882401) (6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625) := by simp only [q11EdgeS005G019082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge10 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge9.trans hBridge8
  have hInt11 : (6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6336912917459240850791297395636497586660561741889198825554196738379121913243882401 : Int) * (282143100643161600649 : Int) * (1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625 : Int) = (1787916259037653392455303864038147313459884353598850893713168995623822530635931176178629816934281278249 : Int) * 6509512051072641749009632016490424499111685194723879532984376998806599490822110847541375390625 * 284044973821821486822025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P02LogP4 * (q11EdgeS005G019082P02LogY ^ 2)) = N3.frac (1787916259037653392455303864038147313459884353598850893713168995623822530635931176178629816934281278249) (1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1787916259037653392455303864038147313459884353598850893713168995623822530635931176178629816934281278249 : Int) * 1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625 = (1787916259037653392455303864038147313459884353598850893713168995623822530635931176178629816934281278249 : Int) * 1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P02LogP4 * (q11EdgeS005G019082P02LogY ^ 2)) = q11EdgeS005G019082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 4 q11EdgeS005G019082P02LogP4 q11EdgeS005G019082P02LogP5 q11EdgeS005G019082P02LogP4_exact hBridge19
theorem q11EdgeS005G019082P02LogP6_exact : (q11EdgeS005G019082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P02LogP6 := by
  have hBridge1 : q11EdgeS005G019082P02LogP6 = N3.frac (504448237015205627861885311894119614660692992087194310701071655696837664959123968513400105445919388324225624859020587983601) (525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625) := by simp only [q11EdgeS005G019082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P02LogP5 = N3.frac (1787916259037653392455303864038147313459884353598850893713168995623822530635931176178629816934281278249) (1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625) := by simp only [q11EdgeS005G019082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge10 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge9.trans hBridge8
  have hInt11 : (1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1787916259037653392455303864038147313459884353598850893713168995623822530635931176178629816934281278249 : Int) * (282143100643161600649 : Int) * (525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625 : Int) = (504448237015205627861885311894119614660692992087194310701071655696837664959123968513400105445919388324225624859020587983601 : Int) * 1848994180139760018934521682763681327443697070106156109976261033722945377637322546091162534039160817582467074228515625 * 284044973821821486822025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P02LogP5 * (q11EdgeS005G019082P02LogY ^ 2)) = N3.frac (504448237015205627861885311894119614660692992087194310701071655696837664959123968513400105445919388324225624859020587983601) (525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (504448237015205627861885311894119614660692992087194310701071655696837664959123968513400105445919388324225624859020587983601 : Int) * 525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625 = (504448237015205627861885311894119614660692992087194310701071655696837664959123968513400105445919388324225624859020587983601 : Int) * 525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P02LogP5 * (q11EdgeS005G019082P02LogY ^ 2)) = q11EdgeS005G019082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02LogY ^ 2) 5 q11EdgeS005G019082P02LogP5 q11EdgeS005G019082P02LogP6 q11EdgeS005G019082P02LogP5_exact hBridge19
def q11EdgeS005G019082P02LogPositive : QI := ⟨((-17332246275 : Rat) / 274877906944), ((-69328985097 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082P02LogPositive_exact : logPos q11EdgeS005G019082P02LogArgument q11EdgeS005G019082P02LogK = q11EdgeS005G019082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082P02LogArgument q11EdgeS005G019082P02LogK q11EdgeS005G019082P02LogDown q11EdgeS005G019082P02LogUp q11EdgeS005G019082P02LogY q11EdgeS005G019082P02LogH0 q11EdgeS005G019082P02LogP6 q11EdgeS005G019082P02LogPositive
    q11EdgeS005G019082P02LogDown_exact q11EdgeS005G019082P02LogUp_exact q11EdgeS005G019082P02LogY_exact q11EdgeS005G019082P02LogH0_exact q11EdgeS005G019082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P02LogDown = N3.frac (258080791101) (274877906944) := by simp only [q11EdgeS005G019082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P02LogUp = N3.frac (1032323164405) (1099511627776) := by simp only [q11EdgeS005G019082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P02LogY = N3.frac (-16797115843) (532958698045) := by simp only [q11EdgeS005G019082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082P02LogH0 = N3.frac (1281777477680742530220771958821898257571615965512459798761679292732216214408220400492040111442489611487959707876300155612) (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125) := by simp only [q11EdgeS005G019082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P02LogP6 = N3.frac (504448237015205627861885311894119614660692992087194310701071655696837664959123968513400105445919388324225624859020587983601) (525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625) := by simp only [q11EdgeS005G019082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (258080791101 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (532958698045 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-16797115843 : Int) * 1 < (0 : Int) * 532958698045 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G019082P02LogY) = N3.frac (16797115843) (532958698045) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16797115843) (532958698045))
  have hInt18 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-16797115843 : Int) * (1281777477680742530220771958821898257571615965512459798761679292732216214408220400492040111442489611487959707876300155612 : Int) * (682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625 : Int) = (-21530164777551779250375234957217450837590285241421080099680395029237343731537803758540651951302127836487322812914653228053690560916 : Int) * 532958698045 * 1281352966836853693121623526155231159918482069583566184213548896370001146702664524441175636089138446584649682440361328125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogH0) = N3.frac (-21530164777551779250375234957217450837590285241421080099680395029237343731537803758540651951302127836487322812914653228053690560916) (682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-21530164777551779250375234957217450837590285241421080099680395029237343731537803758540651951302127836487322812914653228053690560916 : Int) * (682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625 : Int) = (-43060329555103558500750469914434901675180570482842160199360790058474687463075607517081303902604255672974645625829306456107381121832 : Int) * 1 * 682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogH0)) = N3.frac (-43060329555103558500750469914434901675180570482842160199360790058474687463075607517081303902604255672974645625829306456107381121832) (682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (279908577678912214172594857091663348043815914455600864524442655437622940290294840932651262690725454277498372364035943318034187939688484348958897705078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16797115843 : Int) * (504448237015205627861885311894119614660692992087194310701071655696837664959123968513400105445919388324225624859020587983601 : Int) * (279908577678912214172594857091663348043815914455600864524442655437622940290294840932651262690725454277498372364035943318034187939688484348958897705078125 : Int) = (8473275473941529483661635988265712917954181326746885193696435144983593147084027158917466068983523137321719464026029359882519781290643 : Int) * 532958698045 * 525197503494498417052464407522067403627068454922529070072384572067469353032791145189595275462027766515046392714766906094981636204414306640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) = N3.frac (8473275473941529483661635988265712917954181326746885193696435144983593147084027158917466068983523137321719464026029359882519781290643) (279908577678912214172594857091663348043815914455600864524442655437622940290294840932651262690725454277498372364035943318034187939688484348958897705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (532958698045 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-16797115843 : Int) * (-16797115843 : Int) * (284044973821821486822025 : Int) = (282143100643161600649 : Int) * 532958698045 * 532958698045 := by decide +kernel
  have hBridge37 : (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) = N3.frac (282143100643161600649) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G019082P02LogY ^ 2) = (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogY) := pow_two q11EdgeS005G019082P02LogY
  have hBridge39 : (q11EdgeS005G019082P02LogY ^ 2) = N3.frac (282143100643161600649) (284044973821821486822025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 284044973821821486822025 - (282143100643161600649 : Int) * 1) * (284044973821821486822025 : Int) = (283762830721178325221376 : Int) * 1 * 284044973821821486822025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2)) = N3.frac (283762830721178325221376) (284044973821821486822025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (279908577678912214172594857091663348043815914455600864524442655437622940290294840932651262690725454277498372364035943318034187939688484348958897705078125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (284044973821821486822025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (279630543278442641696801386164871019027516359027091795491256709007941235448792852983468612412306984713936720712644399448660373019825883892940800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (283762830721178325221376 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (8473275473941529483661635988265712917954181326746885193696435144983593147084027158917466068983523137321719464026029359882519781290643 : Int) * 284044973821821486822025 * (279630543278442641696801386164871019027516359027091795491256709007941235448792852983468612412306984713936720712644399448660373019825883892940800000000000 : Int) = (8473275473941529483661635988265712917954181326746885193696435144983593147084027158917466068983523137321719464026029359882519781290643 : Int) * 279908577678912214172594857091663348043815914455600864524442655437622940290294840932651262690725454277498372364035943318034187939688484348958897705078125 * (283762830721178325221376 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) / ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2))) = N3.frac (8473275473941529483661635988265712917954181326746885193696435144983593147084027158917466068983523137321719464026029359882519781290643) (279630543278442641696801386164871019027516359027091795491256709007941235448792852983468612412306984713936720712644399448660373019825883892940800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (279630543278442641696801386164871019027516359027091795491256709007941235448792852983468612412306984713936720712644399448660373019825883892940800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (139815271639221320848400693082435509513758179513545897745628354503970617724396426491734306206153492356968360356322199724330186509912941946470400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (8473275473941529483661635988265712917954181326746885193696435144983593147084027158917466068983523137321719464026029359882519781290643 : Int) * (139815271639221320848400693082435509513758179513545897745628354503970617724396426491734306206153492356968360356322199724330186509912941946470400000000000 : Int) = (8473275473941529483661635988265712917954181326746885193696435144983593147084027158917466068983523137321719464026029359882519781290643 : Int) * 1 * 279630543278442641696801386164871019027516359027091795491256709007941235448792852983468612412306984713936720712644399448660373019825883892940800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) / ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2)))) = N3.frac (8473275473941529483661635988265712917954181326746885193696435144983593147084027158917466068983523137321719464026029359882519781290643) (139815271639221320848400693082435509513758179513545897745628354503970617724396426491734306206153492356968360356322199724330186509912941946470400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G019082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G019082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G019082P02LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G019082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1032323164405 : Int) * 274877906944 - (258080791101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G019082P02LogUp - q11EdgeS005G019082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1032323164404 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (258080791101 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (1032323164404 : Int) = (1 : Int) * 1099511627776 * (258080791101 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P02LogUp - q11EdgeS005G019082P02LogDown) / q11EdgeS005G019082P02LogDown) = N3.frac (1) (1032323164404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (139815271639221320848400693082435509513758179513545897745628354503970617724396426491734306206153492356968360356322199724330186509912941946470400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-43060329555103558500750469914434901675180570482842160199360790058474687463075607517081303902604255672974645625829306456107381121832 : Int) * 139815271639221320848400693082435509513758179513545897745628354503970617724396426491734306206153492356968360356322199724330186509912941946470400000000000 - (8473275473941529483661635988265712917954181326746885193696435144983593147084027158917466068983523137321719464026029359882519781290643 : Int) * 682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625) * (922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000 : Int) = (-58185338125442871747702730049210504366634279335173307677970483809838916084248740111751345841444852043161613854733955090546645448335692766494393864264343 : Int) * 682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625 * 139815271639221320848400693082435509513758179513545897745628354503970617724396426491734306206153492356968360356322199724330186509912941946470400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) / ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2))))) = N3.frac (-58185338125442871747702730049210504366634279335173307677970483809838916084248740111751345841444852043161613854733955090546645448335692766494393864264343) (922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G019082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-58185338125442871747702730049210504366634279335173307677970483809838916084248740111751345841444852043161613854733955090546645448335692766494393864264343 : Int) * 1 + (0 : Int) * 922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000) * (922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000 : Int) = (-58185338125442871747702730049210504366634279335173307677970483809838916084248740111751345841444852043161613854733955090546645448335692766494393864264343 : Int) * 922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) / ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2))))) + ((q11EdgeS005G019082P02LogK : Rat) * L2.lo)) = N3.frac (-58185338125442871747702730049210504366634279335173307677970483809838916084248740111751345841444852043161613854733955090546645448335692766494393864264343) (922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (139815271639221320848400693082435509513758179513545897745628354503970617724396426491734306206153492356968360356322199724330186509912941946470400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-43060329555103558500750469914434901675180570482842160199360790058474687463075607517081303902604255672974645625829306456107381121832 : Int) * 139815271639221320848400693082435509513758179513545897745628354503970617724396426491734306206153492356968360356322199724330186509912941946470400000000000 + (8473275473941529483661635988265712917954181326746885193696435144983593147084027158917466068983523137321719464026029359882519781290643 : Int) * 682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625) * (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 : Int) = (-290926690627214358179277468965911575911503421450329485804876451483900157637278980989839581499678467727255308720757248389499742615960526080225663756139277 : Int) * 682908208941467606210250446336334003556169392137934528866541652058302437741809129678578048199241942057508671635837671796867041015625 * 139815271639221320848400693082435509513758179513545897745628354503970617724396426491734306206153492356968360356322199724330186509912941946470400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) / ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2))))) = N3.frac (-290926690627214358179277468965911575911503421450329485804876451483900157637278980989839581499678467727255308720757248389499742615960526080225663756139277) (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1032323164404 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-290926690627214358179277468965911575911503421450329485804876451483900157637278980989839581499678467727255308720757248389499742615960526080225663756139277 : Int) * 1032323164404 + (1 : Int) * 4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000) * (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 : Int) = (-290926690622744920581451125122991298323718343260910064489419494040134878636574645667358596655726139028132633165513779138585722620635077704724863756139277 : Int) * 4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 * 1032323164404 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) / ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2))))) + ((q11EdgeS005G019082P02LogUp - q11EdgeS005G019082P02LogDown) / q11EdgeS005G019082P02LogDown)) = N3.frac (-290926690622744920581451125122991298323718343260910064489419494040134878636574645667358596655726139028132633165513779138585722620635077704724863756139277) (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G019082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-290926690622744920581451125122991298323718343260910064489419494040134878636574645667358596655726139028132633165513779138585722620635077704724863756139277 : Int) * 1 + (0 : Int) * 4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000) * (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 : Int) = (-290926690622744920581451125122991298323718343260910064489419494040134878636574645667358596655726139028132633165513779138585722620635077704724863756139277 : Int) * 4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) / ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2))))) + ((q11EdgeS005G019082P02LogUp - q11EdgeS005G019082P02LogDown) / q11EdgeS005G019082P02LogDown)) + ((q11EdgeS005G019082P02LogK : Rat) * L2.hi)) = N3.frac (-290926690622744920581451125122991298323718343260910064489419494040134878636574645667358596655726139028132633165513779138585722620635077704724863756139277) (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000 : Nat) := by decide +kernel
  have hInt114 : (-69328985100 : Int) * 922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000 ≤ (-58185338125442871747702730049210504366634279335173307677970483809838916084248740111751345841444852043161613854733955090546645448335692766494393864264343 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-58185338125442871747702730049210504366634279335173307677970483809838916084248740111751345841444852043161613854733955090546645448335692766494393864264343 : Int) * 1099511627776 < ((-69328985100 : Int)+1) * 922780792818860717599444574344074362790803984789402925121147139726206076981016414845446420960613049555991178351726518180579230965425416846704640000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) / ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2))))) + ((q11EdgeS005G019082P02LogK : Rat) * L2.lo))) = N3.frac (-69328985100) 1099511627776 := root129_rdn_cert (-69328985100 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 : Nat) := by decide +kernel
  have hInt118 : ((-69328985097 : Int)-1) * 4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 < (-290926690622744920581451125122991298323718343260910064489419494040134878636574645667358596655726139028132633165513779138585722620635077704724863756139277 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-290926690622744920581451125122991298323718343260910064489419494040134878636574645667358596655726139028132633165513779138585722620635077704724863756139277 : Int) * 1099511627776 ≤ (-69328985097 : Int) * 4613903964094303587997222871720371813954019923947014625605735698631030384905082074227232104803065247779955891758632590902896154827127084233523200000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) / ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2))))) + ((q11EdgeS005G019082P02LogUp - q11EdgeS005G019082P02LogDown) / q11EdgeS005G019082P02LogDown)) + ((q11EdgeS005G019082P02LogK : Rat) * L2.hi))) = N3.frac (-69328985097) 1099511627776 := root129_rup_cert (-69328985097 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G019082P02LogPositive.lo = N3.frac (-17332246275) (274877906944) := by simp only [q11EdgeS005G019082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G019082P02LogPositive.hi = N3.frac (-69328985097) (1099511627776) := by simp only [q11EdgeS005G019082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-69328985100 : Int) * 274877906944 = (-17332246275 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) / ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2))))) + ((q11EdgeS005G019082P02LogK : Rat) * L2.lo))) = q11EdgeS005G019082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-69328985097 : Int) * 1099511627776 = (-69328985097 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G019082P02LogY * q11EdgeS005G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P02LogY) * q11EdgeS005G019082P02LogP6) / ((1 : Rat) - (q11EdgeS005G019082P02LogY ^ 2))))) + ((q11EdgeS005G019082P02LogUp - q11EdgeS005G019082P02LogDown) / q11EdgeS005G019082P02LogDown)) + ((q11EdgeS005G019082P02LogK : Rat) * L2.hi))) = q11EdgeS005G019082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G019082P02LogValue : QI := ⟨((-17332246275 : Rat) / 274877906944), ((-69328985097 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082P02LogValue_exact : logI q11EdgeS005G019082P02LogArgument = q11EdgeS005G019082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082P02LogArgument q11EdgeS005G019082P02LogK q11EdgeS005G019082P02LogPositive q11EdgeS005G019082P02LogValue q11EdgeS005G019082P02LogK_exact q11EdgeS005G019082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P02LogArgument = N3.frac (106009685605807222372452176915429634383641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (106009685605807222372452176915429634383641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P02LogPositive.lo = N3.frac (-17332246275) (274877906944) := by simp only [q11EdgeS005G019082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082P02LogPositive.hi = N3.frac (-69328985097) (1099511627776) := by simp only [q11EdgeS005G019082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082P02LogValue.lo = N3.frac (-17332246275) (274877906944) := by simp only [q11EdgeS005G019082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082P02LogValue.hi = N3.frac (-69328985097) (1099511627776) := by simp only [q11EdgeS005G019082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-17332246275 : Int) * 274877906944 = (-17332246275 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P02LogPositive.lo = q11EdgeS005G019082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-69328985097 : Int) * 1099511627776 = (-69328985097 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082P02LogPositive.hi = q11EdgeS005G019082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082P02AtanMagnitude : Rat := ((18745689520461813371 : Rat) / 325051203243750000000)
def q11EdgeS005G019082P02AtanReduced : Rat := ((18745689520461813371 : Rat) / 325051203243750000000)
def q11EdgeS005G019082P02AtanRatio : Rat := ((18745689520461813371 : Rat) / 325051203243750000000)
def q11EdgeS005G019082P02AtanDown : Rat := ((31704395173 : Rat) / 549755813888)
def q11EdgeS005G019082P02AtanUp : Rat := ((63408790347 : Rat) / 1099511627776)
def q11EdgeS005G019082P02AtanIndex : Nat := 0
theorem q11EdgeS005G019082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082P02AtanArgument = q11EdgeS005G019082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082P02AtanArgument = N3.frac (-18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-18745689520461813371 : Int) * 1 < (0 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G019082P02AtanArgument) = N3.frac (18745689520461813371) (325051203243750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-18745689520461813371) (325051203243750000000))
  have hBridge8 : q11EdgeS005G019082P02AtanMagnitude = N3.frac (18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (18745689520461813371 : Int) * 325051203243750000000 = (18745689520461813371 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G019082P02AtanArgument) = q11EdgeS005G019082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G019082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082P02AtanMagnitude = q11EdgeS005G019082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G019082P02AtanMagnitude = N3.frac (18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (18745689520461813371 : Int) * 1 ≤ (1 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082P02AtanReduced = N3.frac (18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18745689520461813371 : Int) * 325051203243750000000 = (18745689520461813371 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P02AtanMagnitude = q11EdgeS005G019082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082P02AtanIndex_exact : atIdx q11EdgeS005G019082P02AtanReduced = q11EdgeS005G019082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G019082P02AtanReduced = N3.frac (18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (18745689520461813371 : Int) * 8 < (1 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G019082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G019082P02AtanIndex]
theorem q11EdgeS005G019082P02AtanRatio_exact : (q11EdgeS005G019082P02AtanReduced - (q11EdgeS005G019082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082P02AtanReduced * ((q11EdgeS005G019082P02AtanIndex : Rat) / 4)) = q11EdgeS005G019082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G019082P02AtanReduced = N3.frac (18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G019082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G019082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G019082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((18745689520461813371 : Int) * 1 - (0 : Int) * 325051203243750000000) * (325051203243750000000 : Int) = (18745689520461813371 : Int) * 325051203243750000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082P02AtanReduced - ((q11EdgeS005G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (18745689520461813371) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18745689520461813371 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 325051203243750000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P02AtanReduced * ((q11EdgeS005G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082P02AtanReduced * ((q11EdgeS005G019082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (18745689520461813371 : Int) * 1 * (325051203243750000000 : Int) = (18745689520461813371 : Int) * 325051203243750000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082P02AtanReduced - ((q11EdgeS005G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P02AtanReduced * ((q11EdgeS005G019082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18745689520461813371) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082P02AtanRatio = N3.frac (18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (18745689520461813371 : Int) * 325051203243750000000 = (18745689520461813371 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082P02AtanReduced - ((q11EdgeS005G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P02AtanReduced * ((q11EdgeS005G019082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082P02AtanDown_exact : rdn q11EdgeS005G019082P02AtanRatio = q11EdgeS005G019082P02AtanDown := by
  have hBridge1 : q11EdgeS005G019082P02AtanRatio = N3.frac (18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (325051203243750000000 : Nat) := by decide +kernel
  have hInt3 : (63408790346 : Int) * 325051203243750000000 ≤ (18745689520461813371 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (18745689520461813371 : Int) * 1099511627776 < ((63408790346 : Int)+1) * 325051203243750000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082P02AtanRatio) = N3.frac (63408790346) 1099511627776 := root129_rdn_cert (63408790346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (63408790346 : Int) * 549755813888 = (31704395173 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082P02AtanRatio) = q11EdgeS005G019082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082P02AtanUp_exact : rup q11EdgeS005G019082P02AtanRatio = q11EdgeS005G019082P02AtanUp := by
  have hBridge1 : q11EdgeS005G019082P02AtanRatio = N3.frac (18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (325051203243750000000 : Nat) := by decide +kernel
  have hInt3 : ((63408790347 : Int)-1) * 325051203243750000000 < (18745689520461813371 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (18745689520461813371 : Int) * 1099511627776 ≤ (63408790347 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082P02AtanRatio) = N3.frac (63408790347) 1099511627776 := root129_rup_cert (63408790347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P02AtanUp = N3.frac (63408790347) (1099511627776) := by simp only [q11EdgeS005G019082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (63408790347 : Int) * 1099511627776 = (63408790347 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082P02AtanRatio) = q11EdgeS005G019082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082P02AtanH0 : Rat := ((793465581373632365711004130154355469982995136548680498055717187438976066692497768760781858768897828786697338163544866487 : Rat) / (315 * 2 ^ 390))
def q11EdgeS005G019082P02AtanH1 : Rat := ((874344345419621997690754765095066174399195070889994194571103019768720723496541498854792107892337 : Rat) / (315 * 2 ^ 312))
def q11EdgeS005G019082P02AtanH2 : Rat := ((1735119018992721327116172049530167516902182331675028310692494589912342567 : Rat) / (315 * 2 ^ 234))
def q11EdgeS005G019082P02AtanH3 : Rat := ((819973902495313288365134572297349573903845344845 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G019082P02AtanH4 : Rat := ((301409044170968956285693 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G019082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P02AtanP1 : Rat := ((1005168673285745699929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G019082P02AtanP2 : Rat := ((1010364061755026181107828853461914110605041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G019082P02AtanP3 : Rat := ((1015586303489896903553711334799800134950860511359511962220742089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G019082P02AtanP4 : Rat := ((1020835537286114358580919412711778875121767125062184357832320059671992050423094611681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G019082P02AtanP5 : Rat := ((1026111902656824956255246453720879808145250249128126525697906257870208753259251513982712099713975804270649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G019082P02AtanP6 : Rat := ((1031415539836272979502521488988562873842723691349186114545842968187812767611538234320650950068183738071303245073464305856083921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G019082P02AtanH6_exact : hsum (-q11EdgeS005G019082P02AtanDown ^ 2) 6 0 = q11EdgeS005G019082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge8 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (-1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082P02AtanH5_exact : hsum (-q11EdgeS005G019082P02AtanDown ^ 2) 5 1 = q11EdgeS005G019082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge8 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (-1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1005168673285745699929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH6)) = q11EdgeS005G019082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P02AtanDown ^ 2) 5 0 q11EdgeS005G019082P02AtanH6 q11EdgeS005G019082P02AtanH5 q11EdgeS005G019082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_660cc7ec866e9faf : q11EdgeS005G019082P02AtanH4 = N3.frac (301409044170968956285693) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanH4_exact : hsum (-q11EdgeS005G019082P02AtanDown ^ 2) 4 2 = q11EdgeS005G019082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge8 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (-1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P02AtanH4 = N3.frac (301409044170968956285693) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_660cc7ec866e9faf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1005168673285745699929 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-91378970298704154539 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH5) = N3.frac (-91378970298704154539) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-91378970298704154539 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301409044170968956285693 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH5)) = N3.frac (301409044170968956285693) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301409044170968956285693 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301409044170968956285693 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH5)) = q11EdgeS005G019082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P02AtanDown ^ 2) 4 1 q11EdgeS005G019082P02AtanH5 q11EdgeS005G019082P02AtanH4 q11EdgeS005G019082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_01930cca25adba22 : q11EdgeS005G019082P02AtanH3 = N3.frac (819973902495313288365134572297349573903845344845) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanH3_exact : hsum (-q11EdgeS005G019082P02AtanDown ^ 2) 3 3 = q11EdgeS005G019082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge8 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (-1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P02AtanH3 = N3.frac (819973902495313288365134572297349573903845344845) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_01930cca25adba22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P02AtanH4 = N3.frac (301409044170968956285693) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_660cc7ec866e9faf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1005168673285745699929 : Int) * (301409044170968956285693 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-302966929045657589205449443651374950373815797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH4) = N3.frac (-302966929045657589205449443651374950373815797) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-302966929045657589205449443651374950373815797 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (819973902495313288365134572297349573903845344845 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH4)) = N3.frac (819973902495313288365134572297349573903845344845) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (819973902495313288365134572297349573903845344845 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (819973902495313288365134572297349573903845344845 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH4)) = q11EdgeS005G019082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P02AtanDown ^ 2) 3 2 q11EdgeS005G019082P02AtanH4 q11EdgeS005G019082P02AtanH3 q11EdgeS005G019082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_93bd4e6b7367ea10 : q11EdgeS005G019082P02AtanH2 = N3.frac (1735119018992721327116172049530167516902182331675028310692494589912342567) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanH2_exact : hsum (-q11EdgeS005G019082P02AtanDown ^ 2) 2 4 = q11EdgeS005G019082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge8 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (-1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P02AtanH2 = N3.frac (1735119018992721327116172049530167516902182331675028310692494589912342567) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_93bd4e6b7367ea10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P02AtanH3 = N3.frac (819973902495313288365134572297349573903845344845) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_01930cca25adba22
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1005168673285745699929 : Int) * (819973902495313288365134572297349573903845344845 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-824212079700149463477285552728579423099425862381820241692302897016005 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH3) = N3.frac (-824212079700149463477285552728579423099425862381820241692302897016005) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-824212079700149463477285552728579423099425862381820241692302897016005 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1735119018992721327116172049530167516902182331675028310692494589912342567 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH3)) = N3.frac (1735119018992721327116172049530167516902182331675028310692494589912342567) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1735119018992721327116172049530167516902182331675028310692494589912342567 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1735119018992721327116172049530167516902182331675028310692494589912342567 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH3)) = q11EdgeS005G019082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P02AtanDown ^ 2) 2 3 q11EdgeS005G019082P02AtanH3 q11EdgeS005G019082P02AtanH2 q11EdgeS005G019082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9a45917bb19036c5 : q11EdgeS005G019082P02AtanH1 = N3.frac (874344345419621997690754765095066174399195070889994194571103019768720723496541498854792107892337) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanH1_exact : hsum (-q11EdgeS005G019082P02AtanDown ^ 2) 1 5 = q11EdgeS005G019082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge8 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (-1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P02AtanH1 = N3.frac (874344345419621997690754765095066174399195070889994194571103019768720723496541498854792107892337) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9a45917bb19036c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P02AtanH2 = N3.frac (1735119018992721327116172049530167516902182331675028310692494589912342567) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_93bd4e6b7367ea10
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1005168673285745699929 : Int) * (1735119018992721327116172049530167516902182331675028310692494589912342567 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-1744087282313778291578356576039185105820455857851668102488264689611585905674351740563435577743 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH2) = N3.frac (-1744087282313778291578356576039185105820455857851668102488264689611585905674351740563435577743) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-1744087282313778291578356576039185105820455857851668102488264689611585905674351740563435577743 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (874344345419621997690754765095066174399195070889994194571103019768720723496541498854792107892337 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH2)) = N3.frac (874344345419621997690754765095066174399195070889994194571103019768720723496541498854792107892337) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (874344345419621997690754765095066174399195070889994194571103019768720723496541498854792107892337 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (874344345419621997690754765095066174399195070889994194571103019768720723496541498854792107892337 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH2)) = q11EdgeS005G019082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P02AtanDown ^ 2) 1 4 q11EdgeS005G019082P02AtanH2 q11EdgeS005G019082P02AtanH1 q11EdgeS005G019082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff850e60d67c02c5 : q11EdgeS005G019082P02AtanH0 = N3.frac (793465581373632365711004130154355469982995136548680498055717187438976066692497768760781858768897828786697338163544866487) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanH0_exact : hsum (-q11EdgeS005G019082P02AtanDown ^ 2) 0 6 = q11EdgeS005G019082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge8 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (-1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P02AtanH0 = N3.frac (793465581373632365711004130154355469982995136548680498055717187438976066692497768760781858768897828786697338163544866487) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ff850e60d67c02c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P02AtanH1 = N3.frac (874344345419621997690754765095066174399195070889994194571103019768720723496541498854792107892337) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9a45917bb19036c5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1005168673285745699929 : Int) * (874344345419621997690754765095066174399195070889994194571103019768720723496541498854792107892337 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-878863545680335208541318264539784327412407143902906770120407590617684220885997165329748929582070531964282121040544073 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH1) = N3.frac (-878863545680335208541318264539784327412407143902906770120407590617684220885997165329748929582070531964282121040544073) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-878863545680335208541318264539784327412407143902906770120407590617684220885997165329748929582070531964282121040544073 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793465581373632365711004130154355469982995136548680498055717187438976066692497768760781858768897828786697338163544866487 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH1)) = N3.frac (793465581373632365711004130154355469982995136548680498055717187438976066692497768760781858768897828786697338163544866487) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793465581373632365711004130154355469982995136548680498055717187438976066692497768760781858768897828786697338163544866487 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793465581373632365711004130154355469982995136548680498055717187438976066692497768760781858768897828786697338163544866487 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P02AtanDown ^ 2)) * q11EdgeS005G019082P02AtanH1)) = q11EdgeS005G019082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P02AtanDown ^ 2) 0 5 q11EdgeS005G019082P02AtanH1 q11EdgeS005G019082P02AtanH0 q11EdgeS005G019082P02AtanH1_exact hBridge33
theorem q11EdgeS005G019082P02AtanP0_exact : (q11EdgeS005G019082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G019082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3d0a2bb517120713 : q11EdgeS005G019082P02AtanP1 = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanP1_exact : (q11EdgeS005G019082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G019082P02AtanP1 = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d0a2bb517120713
  have hBridge2 : q11EdgeS005G019082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge10 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1005168673285745699929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P02AtanP0 * (q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1005168673285745699929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1005168673285745699929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P02AtanP0 * (q11EdgeS005G019082P02AtanDown ^ 2)) = q11EdgeS005G019082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02AtanDown ^ 2) 0 q11EdgeS005G019082P02AtanP0 q11EdgeS005G019082P02AtanP1 q11EdgeS005G019082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4d14bb4b711ab83f : q11EdgeS005G019082P02AtanP2 = N3.frac (1010364061755026181107828853461914110605041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanP2_exact : (q11EdgeS005G019082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G019082P02AtanP2 = N3.frac (1010364061755026181107828853461914110605041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4d14bb4b711ab83f
  have hBridge2 : q11EdgeS005G019082P02AtanP1 = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d0a2bb517120713
  have hBridge3 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge10 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1005168673285745699929 : Int) * (1005168673285745699929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1010364061755026181107828853461914110605041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P02AtanP1 * (q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (1010364061755026181107828853461914110605041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1010364061755026181107828853461914110605041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1010364061755026181107828853461914110605041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P02AtanP1 * (q11EdgeS005G019082P02AtanDown ^ 2)) = q11EdgeS005G019082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02AtanDown ^ 2) 1 q11EdgeS005G019082P02AtanP1 q11EdgeS005G019082P02AtanP2 q11EdgeS005G019082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6ca53ea2700e7610 : q11EdgeS005G019082P02AtanP3 = N3.frac (1015586303489896903553711334799800134950860511359511962220742089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanP3_exact : (q11EdgeS005G019082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G019082P02AtanP3 = N3.frac (1015586303489896903553711334799800134950860511359511962220742089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6ca53ea2700e7610
  have hBridge2 : q11EdgeS005G019082P02AtanP2 = N3.frac (1010364061755026181107828853461914110605041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4d14bb4b711ab83f
  have hBridge3 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge10 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1010364061755026181107828853461914110605041 : Int) * (1005168673285745699929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1015586303489896903553711334799800134950860511359511962220742089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P02AtanP2 * (q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (1015586303489896903553711334799800134950860511359511962220742089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1015586303489896903553711334799800134950860511359511962220742089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1015586303489896903553711334799800134950860511359511962220742089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P02AtanP2 * (q11EdgeS005G019082P02AtanDown ^ 2)) = q11EdgeS005G019082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02AtanDown ^ 2) 2 q11EdgeS005G019082P02AtanP2 q11EdgeS005G019082P02AtanP3 q11EdgeS005G019082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_79be3a23a2ce6b70 : q11EdgeS005G019082P02AtanP4 = N3.frac (1020835537286114358580919412711778875121767125062184357832320059671992050423094611681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanP4_exact : (q11EdgeS005G019082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G019082P02AtanP4 = N3.frac (1020835537286114358580919412711778875121767125062184357832320059671992050423094611681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_79be3a23a2ce6b70
  have hBridge2 : q11EdgeS005G019082P02AtanP3 = N3.frac (1015586303489896903553711334799800134950860511359511962220742089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6ca53ea2700e7610
  have hBridge3 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge10 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1015586303489896903553711334799800134950860511359511962220742089 : Int) * (1005168673285745699929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1020835537286114358580919412711778875121767125062184357832320059671992050423094611681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P02AtanP3 * (q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (1020835537286114358580919412711778875121767125062184357832320059671992050423094611681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1020835537286114358580919412711778875121767125062184357832320059671992050423094611681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1020835537286114358580919412711778875121767125062184357832320059671992050423094611681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P02AtanP3 * (q11EdgeS005G019082P02AtanDown ^ 2)) = q11EdgeS005G019082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02AtanDown ^ 2) 3 q11EdgeS005G019082P02AtanP3 q11EdgeS005G019082P02AtanP4 q11EdgeS005G019082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_76719049a6c2e0a1 : q11EdgeS005G019082P02AtanP5 = N3.frac (1026111902656824956255246453720879808145250249128126525697906257870208753259251513982712099713975804270649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanP5_exact : (q11EdgeS005G019082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G019082P02AtanP5 = N3.frac (1026111902656824956255246453720879808145250249128126525697906257870208753259251513982712099713975804270649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_76719049a6c2e0a1
  have hBridge2 : q11EdgeS005G019082P02AtanP4 = N3.frac (1020835537286114358580919412711778875121767125062184357832320059671992050423094611681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_79be3a23a2ce6b70
  have hBridge3 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge10 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1020835537286114358580919412711778875121767125062184357832320059671992050423094611681 : Int) * (1005168673285745699929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1026111902656824956255246453720879808145250249128126525697906257870208753259251513982712099713975804270649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P02AtanP4 * (q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (1026111902656824956255246453720879808145250249128126525697906257870208753259251513982712099713975804270649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1026111902656824956255246453720879808145250249128126525697906257870208753259251513982712099713975804270649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1026111902656824956255246453720879808145250249128126525697906257870208753259251513982712099713975804270649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P02AtanP4 * (q11EdgeS005G019082P02AtanDown ^ 2)) = q11EdgeS005G019082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02AtanDown ^ 2) 4 q11EdgeS005G019082P02AtanP4 q11EdgeS005G019082P02AtanP5 q11EdgeS005G019082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f084a7bba4901e32 : q11EdgeS005G019082P02AtanP6 = N3.frac (1031415539836272979502521488988562873842723691349186114545842968187812767611538234320650950068183738071303245073464305856083921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanP6_exact : (q11EdgeS005G019082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G019082P02AtanP6 = N3.frac (1031415539836272979502521488988562873842723691349186114545842968187812767611538234320650950068183738071303245073464305856083921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f084a7bba4901e32
  have hBridge2 : q11EdgeS005G019082P02AtanP5 = N3.frac (1026111902656824956255246453720879808145250249128126525697906257870208753259251513982712099713975804270649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_76719049a6c2e0a1
  have hBridge3 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31704395173 : Int) * (31704395173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005168673285745699929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P02AtanDown ^ 2) = (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanDown) := pow_two q11EdgeS005G019082P02AtanDown
  have hBridge10 : (q11EdgeS005G019082P02AtanDown ^ 2) = N3.frac (1005168673285745699929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1026111902656824956255246453720879808145250249128126525697906257870208753259251513982712099713975804270649 : Int) * (1005168673285745699929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1031415539836272979502521488988562873842723691349186114545842968187812767611538234320650950068183738071303245073464305856083921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P02AtanP5 * (q11EdgeS005G019082P02AtanDown ^ 2)) = N3.frac (1031415539836272979502521488988562873842723691349186114545842968187812767611538234320650950068183738071303245073464305856083921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1031415539836272979502521488988562873842723691349186114545842968187812767611538234320650950068183738071303245073464305856083921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1031415539836272979502521488988562873842723691349186114545842968187812767611538234320650950068183738071303245073464305856083921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P02AtanP5 * (q11EdgeS005G019082P02AtanDown ^ 2)) = q11EdgeS005G019082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P02AtanDown ^ 2) 5 q11EdgeS005G019082P02AtanP5 q11EdgeS005G019082P02AtanP6 q11EdgeS005G019082P02AtanP5_exact hBridge19
def q11EdgeS005G019082P02AtanSeries : QI := ⟨((98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Rat) / (4095 * 2 ^ 507)), ((98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G019082P02AtanShifted : QI := ⟨((98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Rat) / (4095 * 2 ^ 507)), ((98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G019082P02AtanPositive : QI := ⟨((98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Rat) / (4095 * 2 ^ 507)), ((98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G019082P02AtanValue : QI := ⟨((-31669317397 : Rat) / 549755813888), ((-7917329349 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_7d5d3fd887562f2e : q11EdgeS005G019082P02AtanSeries.lo = N3.frac (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8946fd8f45ffc257 : q11EdgeS005G019082P02AtanSeries.hi = N3.frac (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanSeries_exact : atser q11EdgeS005G019082P02AtanRatio = q11EdgeS005G019082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082P02AtanRatio q11EdgeS005G019082P02AtanDown q11EdgeS005G019082P02AtanUp q11EdgeS005G019082P02AtanH0 q11EdgeS005G019082P02AtanP6 q11EdgeS005G019082P02AtanSeries
    q11EdgeS005G019082P02AtanDown_exact q11EdgeS005G019082P02AtanUp_exact q11EdgeS005G019082P02AtanH0_exact q11EdgeS005G019082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P02AtanDown = N3.frac (31704395173) (549755813888) := by simp only [q11EdgeS005G019082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P02AtanUp = N3.frac (63408790347) (1099511627776) := by simp only [q11EdgeS005G019082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P02AtanH0 = N3.frac (793465581373632365711004130154355469982995136548680498055717187438976066692497768760781858768897828786697338163544866487) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ff850e60d67c02c5
  have hBridge7 : q11EdgeS005G019082P02AtanP6 = N3.frac (1031415539836272979502521488988562873842723691349186114545842968187812767611538234320650950068183738071303245073464305856083921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f084a7bba4901e32
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (31704395173 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G019082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (31704395173 : Int) * (793465581373632365711004130154355469982995136548680498055717187438976066692497768760781858768897828786697338163544866487 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (25156346348043828684924530057048811307455017399276461862076915882493409040908152335212602554858612045515147534684240549619372267251 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanH0) = N3.frac (25156346348043828684924530057048811307455017399276461862076915882493409040908152335212602554858612045515147534684240549619372267251) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31704395173 : Int) * (1031415539836272979502521488988562873842723691349186114545842968187812767611538234320650950068183738071303245073464305856083921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (32700405862542322261650070236817765429666256961183878107485848887829683666891023535300588915559588526184922932926377768971422697635313333 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanP6) = N3.frac (32700405862542322261650070236817765429666256961183878107485848887829683666891023535300588915559588526184922932926377768971422697635313333) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (32700405862542322261650070236817765429666256961183878107485848887829683666891023535300588915559588526184922932926377768971422697635313333 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (32700405862542322261650070236817765429666256961183878107485848887829683666891023535300588915559588526184922932926377768971422697635313333 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanP6) / (13 : Rat)) = N3.frac (32700405862542322261650070236817765429666256961183878107485848887829683666891023535300588915559588526184922932926377768971422697635313333) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((25156346348043828684924530057048811307455017399276461862076915882493409040908152335212602554858612045515147534684240549619372267251 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (32700405862542322261650070236817765429666256961183878107485848887829683666891023535300588915559588526184922932926377768971422697635313333 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanH0) - ((q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanP6) / (13 : Rat))) = N3.frac (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((25156346348043828684924530057048811307455017399276461862076915882493409040908152335212602554858612045515147534684240549619372267251 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (32700405862542322261650070236817765429666256961183878107485848887829683666891023535300588915559588526184922932926377768971422697635313333 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98839509038784709665479542853195851963305940476340312973390536175560771052433458435480064222846025927751352682489906539136607402448855797605147190458486967 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanH0) + ((q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanP6) / (13 : Rat))) = N3.frac (98839509038784709665479542853195851963305940476340312973390536175560771052433458435480064222846025927751352682489906539136607402448855797605147190458486967) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((63408790347 : Int) * 549755813888 - (31704395173 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G019082P02AtanUp - q11EdgeS005G019082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((98839509038784709665479542853195851963305940476340312973390536175560771052433458435480064222846025927751352682489906539136607402448855797605147190458486967 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanH0) + ((q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P02AtanUp - q11EdgeS005G019082P02AtanDown)) = N3.frac (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G019082P02AtanSeries.lo = N3.frac (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d5d3fd887562f2e
  have hBridge52 : q11EdgeS005G019082P02AtanSeries.hi = N3.frac (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8946fd8f45ffc257
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanH0) - ((q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanP6) / (13 : Rat))) = q11EdgeS005G019082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanH0) + ((q11EdgeS005G019082P02AtanDown * q11EdgeS005G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P02AtanUp - q11EdgeS005G019082P02AtanDown)) = q11EdgeS005G019082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c7cf7d64190a6ef8 : q11EdgeS005G019082P02AtanShifted.lo = N3.frac (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4144c36d4c1322e : q11EdgeS005G019082P02AtanShifted.hi = N3.frac (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanShifted_exact : atanS q11EdgeS005G019082P02AtanReduced = q11EdgeS005G019082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082P02AtanReduced q11EdgeS005G019082P02AtanRatio q11EdgeS005G019082P02AtanIndex q11EdgeS005G019082P02AtanSeries q11EdgeS005G019082P02AtanShifted
    q11EdgeS005G019082P02AtanIndex_exact q11EdgeS005G019082P02AtanRatio_exact q11EdgeS005G019082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P02AtanSeries.lo = N3.frac (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d5d3fd887562f2e
  have hBridge5 : q11EdgeS005G019082P02AtanSeries.hi = N3.frac (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8946fd8f45ffc257
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G019082P02AtanSeries.lo) = N3.frac (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G019082P02AtanSeries.hi) = N3.frac (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G019082P02AtanShifted.lo = N3.frac (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7cf7d64190a6ef8
  have hBridge17 : q11EdgeS005G019082P02AtanShifted.hi = N3.frac (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4144c36d4c1322e
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G019082P02AtanSeries.lo) = q11EdgeS005G019082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G019082P02AtanSeries.hi) = q11EdgeS005G019082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G019082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fdb5afb0ab1a78e6 : q11EdgeS005G019082P02AtanPositive.lo = N3.frac (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cf821f600050084 : q11EdgeS005G019082P02AtanPositive.hi = N3.frac (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P02AtanPositive_exact : atanP q11EdgeS005G019082P02AtanMagnitude = q11EdgeS005G019082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082P02AtanMagnitude q11EdgeS005G019082P02AtanReduced q11EdgeS005G019082P02AtanShifted q11EdgeS005G019082P02AtanPositive
    q11EdgeS005G019082P02AtanReduced_exact q11EdgeS005G019082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P02AtanMagnitude = N3.frac (18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (18745689520461813371 : Int) * 1 ≤ (1 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P02AtanShifted.lo = N3.frac (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7cf7d64190a6ef8
  have hBridge10 : q11EdgeS005G019082P02AtanShifted.hi = N3.frac (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4144c36d4c1322e
  have hBridge11 : q11EdgeS005G019082P02AtanPositive.lo = N3.frac (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdb5afb0ab1a78e6
  have hBridge12 : q11EdgeS005G019082P02AtanPositive.hi = N3.frac (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1cf821f600050084
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt15 : (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G019082P02AtanShifted.lo = q11EdgeS005G019082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G019082P02AtanShifted.hi = q11EdgeS005G019082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G019082P02AtanValue_exact : atanI q11EdgeS005G019082P02AtanArgument = q11EdgeS005G019082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082P02AtanArgument q11EdgeS005G019082P02AtanMagnitude q11EdgeS005G019082P02AtanPositive q11EdgeS005G019082P02AtanValue
    q11EdgeS005G019082P02AtanMagnitude_exact q11EdgeS005G019082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P02AtanArgument = N3.frac (-18745689520461813371) (325051203243750000000) := by simp only [q11EdgeS005G019082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-18745689520461813371 : Int) * 1 < (0 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P02AtanPositive.lo = N3.frac (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdb5afb0ab1a78e6
  have hBridge10 : q11EdgeS005G019082P02AtanPositive.hi = N3.frac (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1cf821f600050084
  have hBridge11 : (-q11EdgeS005G019082P02AtanPositive.hi) = N3.frac (-98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127) (((4095 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4095 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (-63338634794 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) ≤ (-98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1090773754329890599308639728905064226555983503326604563990058495336462105931389979668044918309795046273905166652720043259361093253190121452762437458474303488 rfl
  have hInt14 : (-98839509040345202867816455473741218254321933643093304842801309718379160670312596285878860635735754137229502050397559283636382807814683368455572669990867127 : Int) * 1099511627776 < ((-63338634794 : Int)+1) * ((4095 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 625006666704951123277473782584090145069891591527328276065503508164807384792084235019569933283750876738303597699581843560830223937901166170070243562773020671 rfl
  have hBridge15 : (rdn (-q11EdgeS005G019082P02AtanPositive.hi)) = N3.frac (-63338634794) 1099511627776 := root129_rdn_cert (-63338634794 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G019082P02AtanPositive.lo) = N3.frac (-98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177) (((4095 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4095 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt18 : ((-63338634792 : Int)-1) * ((4095 * 2 ^ 507 : Nat) : Int) < (-98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1090796405650072280958734755664282873141560027116930605787610081722143077879466373409246953988126125231755607377890340985384488692178488693312573032814870527 rfl
  have hInt19 : (-98839509038784689064223849451532827123761691281148092283648650629717563336348659102779354081501198688380335879949135042635159658830861345608847680211087177 : Int) * 1099511627776 ≤ (-63338634792 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 624984015384769441627378755824871498484315067737002234267951921779126412844007841278367897605419797780453156974411545834806828498912798929520107988432453632 rfl
  have hBridge20 : (rup (-q11EdgeS005G019082P02AtanPositive.lo)) = N3.frac (-63338634792) 1099511627776 := root129_rup_cert (-63338634792 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G019082P02AtanValue.lo = N3.frac (-31669317397) (549755813888) := by simp only [q11EdgeS005G019082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G019082P02AtanValue.hi = N3.frac (-7917329349) (137438953472) := by simp only [q11EdgeS005G019082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-63338634794 : Int) * 549755813888 = (-31669317397 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G019082P02AtanPositive.hi)) = q11EdgeS005G019082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-63338634792 : Int) * 137438953472 = (-7917329349 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G019082P02AtanPositive.lo)) = q11EdgeS005G019082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G019082P02 : EV := ⟨⟨((2001709395 : Rat) / 1099511627776), ((1000854699 : Rat) / 549755813888)⟩, ⟨((-17332246275 : Rat) / 549755813888), ((-69328985097 : Rat) / 2199023255552)⟩, ⟨((-31669317397 : Rat) / 549755813888), ((-7917329349 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G019082P02AtU_exact : edge q11EdgeS005G019082P02U q11EdgeS005G019082Y = q11EdgeS005G019082P02 := by
  refine q11Edge082_exact q11EdgeS005G019082P02U q11EdgeS005G019082Y q11EdgeS005G019082P02LogArgument q11EdgeS005G019082P02AtanArgument q11EdgeS005G019082P02LogValue q11EdgeS005G019082P02AtanValue q11EdgeS005G019082P02
    q11EdgeS005G019082P02LogArgument_exact q11EdgeS005G019082P02AtanArgument_exact q11EdgeS005G019082P02LogValue_exact q11EdgeS005G019082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P02U = N3.frac (-18745689520461813371) (336019785482100605000) := by simp only [q11EdgeS005G019082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (336019785482100605000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-18745689520461813371 : Int) * 1 < (0 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G019082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082P02LogValue.lo = N3.frac (-17332246275) (274877906944) := by simp only [q11EdgeS005G019082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082P02LogValue.hi = N3.frac (-69328985097) (1099511627776) := by simp only [q11EdgeS005G019082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-17332246275 : Int) * (549755813888 : Int) = (-17332246275 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.lo) = N3.frac (-17332246275) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-69328985097 : Int) * (2199023255552 : Int) = (-69328985097 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.hi) = N3.frac (-69328985097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082P02AtanValue.lo = N3.frac (-31669317397) (549755813888) := by simp only [q11EdgeS005G019082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082P02AtanValue.hi = N3.frac (-7917329349) (137438953472) := by simp only [q11EdgeS005G019082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-69328985097 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2268352240649 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.hi) - (1 : Rat)) = N3.frac (-2268352240649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-18745689520461813371 : Int) * (-2268352240649 : Int) * (738915322600733538230688808960000 : Int) = (42521826826250032693349517917779 : Int) * 336019785482100605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.hi) - (1 : Rat))) = N3.frac (42521826826250032693349517917779) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (-31669317397 : Int) * (2309110383127292306970902528 : Int) = (-128676871572538433831484375 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082P02AtanValue.lo) = N3.frac (-128676871572538433831484375) (2309110383127292306970902528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((42521826826250032693349517917779 : Int) * 2309110383127292306970902528 + (-128676871572538433831484375 : Int) * 738915322600733538230688808960000) * (738915322600733538230688808960000 : Int) = (1345227923037733867274517917779 : Int) * 738915322600733538230688808960000 * 2309110383127292306970902528 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P02AtanValue.lo)) = N3.frac (1345227923037733867274517917779) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-17332246275 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-567088060163 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.lo) - (1 : Rat)) = N3.frac (-567088060163) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (184728830650183384557672202240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-18745689520461813371 : Int) * (-567088060163 : Int) * (184728830650183384557672202240000 : Int) = (10630456706576567440477725839473 : Int) * 336019785482100605000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.lo) - (1 : Rat))) = N3.frac (10630456706576567440477725839473) (184728830650183384557672202240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (577277595781823076742725632 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (-7917329349 : Int) * (577277595781823076742725632 : Int) = (-32169217892118823447734375 : Int) * 67203957096420121 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082P02AtanValue.hi) = N3.frac (-32169217892118823447734375) (577277595781823076742725632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (184728830650183384557672202240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (577277595781823076742725632 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (184728830650183384557672202240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10630456706576567440477725839473 : Int) * 577277595781823076742725632 + (-32169217892118823447734375 : Int) * 184728830650183384557672202240000) * (184728830650183384557672202240000 : Int) = (336306981098543937202725839473 : Int) * 184728830650183384557672202240000 * 577277595781823076742725632 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P02AtanValue.hi)) = N3.frac (336306981098543937202725839473) (184728830650183384557672202240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (738915322600733538230688808960000 : Nat) := by decide +kernel
  have hInt79 : (2001709395 : Int) * 738915322600733538230688808960000 ≤ (1345227923037733867274517917779 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1345227923037733867274517917779 : Int) * 1099511627776 < ((2001709395 : Int)+1) * 738915322600733538230688808960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P02AtanValue.lo))) = N3.frac (2001709395) 1099511627776 := root129_rdn_cert (2001709395 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (184728830650183384557672202240000 : Nat) := by decide +kernel
  have hInt83 : ((2001709398 : Int)-1) * 184728830650183384557672202240000 < (336306981098543937202725839473 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (336306981098543937202725839473 : Int) * 1099511627776 ≤ (2001709398 : Int) * 184728830650183384557672202240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P02AtanValue.hi))) = N3.frac (2001709398) 1099511627776 := root129_rup_cert (2001709398 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082P02.g.lo = N3.frac (2001709395) (1099511627776) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2001709395 : Int) * 1099511627776 = (2001709395 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P02AtanValue.lo))) = q11EdgeS005G019082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082P02.g.hi = N3.frac (1000854699) (549755813888) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2001709398 : Int) * 549755813888 = (1000854699 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P02AtanValue.hi))) = q11EdgeS005G019082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082P02.l.lo = N3.frac (-17332246275) (549755813888) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-17332246275 : Int) * 549755813888 = (-17332246275 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.lo) = q11EdgeS005G019082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082P02.l.hi = N3.frac (-69328985097) (2199023255552) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-69328985097 : Int) * 2199023255552 = (-69328985097 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P02LogValue.hi) = q11EdgeS005G019082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082P02.a.lo = N3.frac (-31669317397) (549755813888) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-31669317397 : Int) * 549755813888 = (-31669317397 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082P02AtanValue.lo = q11EdgeS005G019082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082P02.a.hi = N3.frac (-7917329349) (137438953472) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-7917329349 : Int) * 137438953472 = (-7917329349 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082P02AtanValue.hi = q11EdgeS005G019082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082P02_exact : edge (q11EdgeS005G019082X - pinnedEdge 2) q11EdgeS005G019082Y = q11EdgeS005G019082P02 := by
  rw [q11EdgeS005G019082P02U_exact]
  exact q11EdgeS005G019082P02AtU_exact

end Li2Lean.P0.Q11Data
end
